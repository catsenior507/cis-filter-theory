from manim import *

CJK = "Microsoft YaHei"


class FilterTriangle(Scene):
    """CIS 滤子模型：点 → 邻域滤子 → 测度滤子 → 重心 → 点"""

    def card(self, txt, color, pos, w=2.7, h=1.0, fs=22):
        box = RoundedRectangle(corner_radius=0.12, width=w, height=h, stroke_color=color, stroke_width=2)
        box.move_to(pos)
        lab = Text(txt, font=CJK, font_size=fs).move_to(pos)
        return VGroup(box, lab)

    def construct(self):
        title = Text("CIS 滤子模型：点 → 滤子 → 测度 → 重心", font=CJK, font_size=30).to_edge(UP)
        self.play(Write(title), run_time=1.2)

        a = self.card("点 s", BLUE, LEFT * 4.5)
        b = self.card("邻域滤子", GREEN, ORIGIN)
        c = self.card("测度滤子", ORANGE, RIGHT * 4.5)
        self.play(FadeIn(a), FadeIn(b), FadeIn(c), run_time=1.0)

        arr1 = Arrow(a.get_right(), b.get_left(), buff=0.08, stroke_width=3)
        arr2 = Arrow(b.get_right(), c.get_left(), buff=0.08, stroke_width=3)
        self.play(GrowArrow(arr1), run_time=0.5)
        self.play(GrowArrow(arr2), run_time=0.5)

        l1 = Text("α", font_size=24).next_to(arr1, UP, buff=0.08)
        l2 = Text("β", font_size=24).next_to(arr2, UP, buff=0.08)
        self.play(FadeIn(l1), FadeIn(l2), run_time=0.4)

        arc = ArcBetweenPoints(
            c.get_bottom() + DOWN * 0.25, a.get_bottom() + DOWN * 0.25, angle=1.35, stroke_color=RED
        )
        arc.set_stroke(RED, 3)
        lab_bary = Text("重心 = ∫ x dμ", font=CJK, font_size=22, color=RED).next_to(arc, DOWN, buff=0.12)
        self.play(Create(arc), FadeIn(lab_bary), run_time=1.2)
        self.wait(0.8)

        self.play(FadeOut(VGroup(a, b, c, arr1, arr2, l1, l2, arc, lab_bary)), run_time=0.8)

        # 第二幕：邻域收紧，重心回到 s
        nl = NumberLine(x_range=[-3, 3, 1], length=9, include_numbers=False).shift(DOWN * 1.2)
        self.play(FadeIn(nl), run_time=0.6)

        s_dot = Dot(nl.n2p(0.0), color=RED, radius=0.08)
        s_lab = Text("s", font=CJK, font_size=24, color=RED).next_to(s_dot, UP, buff=0.15)
        self.play(FadeIn(s_dot), FadeIn(s_lab), run_time=0.5)

        note = Text("质量 F_C 全部压进邻域 → 重心随之收敛到 s", font=CJK, font_size=22).shift(UP * 1.9)
        self.play(FadeIn(note), run_time=0.6)

        prev = None
        for w in [4.6, 3.0, 1.8, 1.0, 0.5]:
            seg = Line(nl.n2p(-w / 2), nl.n2p(w / 2), color=YELLOW, stroke_width=7)
            bar = Dot(nl.n2p(0.0), color=YELLOW, radius=0.07)
            grp = VGroup(seg, bar)
            if prev is not None:
                self.play(Transform(prev, grp), run_time=0.55)
            else:
                self.play(Create(seg), FadeIn(bar), run_time=0.6)
                prev = grp
        self.wait(0.5)

        self.play(FadeOut(note), run_time=0.4)
        final = Text("极限 F_C · δₛ", font=CJK, font_size=26, color=RED).shift(UP * 1.9)
        self.play(Write(final), run_time=1.0)
        self.wait(1.5)
