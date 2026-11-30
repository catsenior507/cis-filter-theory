// Local HTTP proxy for the Mathlib cache.
// Reason: this sandbox cannot use Windows' TLS stack (schannel), so curl.exe
// fails with SEC_E_NO_CREDENTIALS on every https:// URL. node's own TLS stack
// works, so node fetches from Azure Blob Storage over HTTPS and re-serves the
// bytes to curl over plain http://127.0.0.1.
//
// Usage:  node cache-proxy.cjs [port]
//   then: MATHLIB_CACHE_GET_URL=http://127.0.0.1:<port> lake exe cache get

const http = require("http");
const https = require("https");

const PORT = Number(process.argv[2] || 8899);
// The cache tool is handed a bare base URL and appends "/f/<hash>.ltar", so the
// storage container has to be supplied here.
const UPSTREAM =
  process.argv[3] || "https://lakecache.blob.core.windows.net/mathlib4-master";
const agent = new https.Agent({ keepAlive: true, maxSockets: 48 });

let ok = 0, miss = 0, err = 0;

const server = http.createServer((req, res) => {
  if (req.method === "HEAD") {
    res.writeHead(200, { "content-type": "application/octet-stream" });
    return res.end();
  }
  const target = UPSTREAM + req.url;
  if (ok + miss + err < 5) console.error(`[proxy] GET ${target}`);
  const up = https.get(target, { agent, headers: { "user-agent": "cache-proxy" } }, (ur) => {
    if (ur.statusCode !== 200) {
      miss++;
      ur.resume();
      res.writeHead(ur.statusCode, { "content-type": "text/plain" });
      res.end(`upstream ${ur.statusCode}`);
      return;
    }
    ok++;
    res.writeHead(200, {
      "content-type": "application/octet-stream",
      "content-length": ur.headers["content-length"] || undefined,
    });
    ur.pipe(res);
  });
  up.on("error", (e) => {
    err++;
    if (!res.headersSent) { res.writeHead(502); res.end("proxy error: " + e.code); }
  });
  req.on("close", () => up.destroy());
});

server.listen(PORT, "127.0.0.1", () => {
  console.error(`cache-proxy listening on http://127.0.0.1:${PORT} -> ${UPSTREAM}`);
});

setInterval(() => {
  if (ok || miss || err) console.error(`[proxy] served=${ok} upstream_miss=${miss} errors=${err}`);
}, 10000).unref();
