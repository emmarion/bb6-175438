From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_val lin3e19_step lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Notation p4 k := (4 ^ N.of_nat k).
Definition exitW (X : list ps) : list ps := removelast X ++ [pinc (lastP X); pB].
Lemma land_low P T : (2 <= P)%nat -> T mod 4 = 0 -> T < p4 (S P) -> okW (lowW T P) ->
  Land P (Z.of_N T) (exitW (lowW T P)).
Proof.
  intros HP H4 Hlt Hok. set (W := lowW T P) in *.
  assert (LW : length W = P) by apply lowW_length.
  assert (HWne : W <> []) by (intro E; rewrite E in LW; cbn in LW; lia).
  pose proof (last_split W HWne) as ES. pose proof (NF_lowW T P) as HN. fold W in HN.
  unfold exitW. rewrite ES in HN. apply NF_app in HN as [Hu Hy]. apply Forall_inv in Hy.
  pose proof (okW_okG W Hok) as HG.
  assert (EvW : Ev W = Z.of_N T).
  { rewrite (Ev_NF W (NF_lowW _ _)). pose proof (Tv_lowW T P) as E. fold W in E.
    rewrite H4, (N.mod_small _ _ Hlt) in E. lia. }
  rewrite ES in HG, LW, EvW. exact (LGen P (Z.of_N T) _ _ Hu Hy HG LW EvW).
Qed.
Fixpoint CL (n M : nat) (T : N) : Prop :=
  match n with
  | O => True
  | S n' => T mod 4 = 0 /\ T < p4 (S M) /\ okW (lowW T M) /\
            match n' with
            | O => True
            | S _ => 2 * p4 (S n') <= 4 * T /\ CL n' (S M) (4 * T - 2 * p4 (S n'))
            end
  end.
Fixpoint ZF (n M : nat) (T : N) : list ps :=
  match n with
  | O => []
  | S n' => match n' with O => exitW (lowW T M) | S _ => ZF n' (S M) (4 * T - 2 * p4 (S n')) end
  end.
Lemma six_LpN n : 6 * LpN n + 2 = 2 * p4 (S n).
Proof. pose proof (lin3e0_fastphi.LpN_q n). lia. Qed.
Theorem abs_CL n : forall M T w G, (1 <= n)%nat -> (2 <= M)%nat -> 6 <= G ->
  (Ev w - Z.of_N (G - 2) = Z.of_N T)%Z -> CL n M T -> Abs M w G (dtsN n) (ZF n M T) 2.
Proof.
  induction n as [|n IH]; intros M T w G Hn HM HG ET HC; [lia|].
  cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq. cbn [CL] in HC. destruct HC as (H4 & Hlt & Hok & HC).
  pose proof (land_low M T HM H4 Hlt Hok) as HL. rewrite <- ET in HL.
  pose proof (LpN_pos n) as HLp.
  apply (AbsS M w G (6 * LpN n) (dtsN n) (exitW (lowW T M))); [exact HG | lia | exact HL |].
  destruct n as [|n].
  - cbn [dtsN ZF]. replace 2 with (6 * LpN 0 - 4) at 2 by reflexivity. apply Abs0.
  - destruct HC as [Hge HC].
    change (ZF (S (S n)) M T) with (ZF (S n) (S M) (4 * T - 2 * p4 (S (S n)))).
    destruct (Land_props M _ _ HM HL) as (_ & _ & _ & EZ).
    apply (IH (S M) (4 * T - 2 * p4 (S (S n)))); [lia | lia | pose proof (LpN_S n); pose proof (LpN_pos n); lia | | exact HC].
    rewrite EZ, ET. pose proof (six_LpN (S n)) as E6. lia.
Qed.
Fixpoint repCA (m : nat) : list ps := match m with O => [] | S m' => [pC; pA] ++ repCA m' end.
Lemma NF_repCA m : NF (repCA m).
Proof. induction m as [|m IH]; [constructor|]. cbn [repCA app]. repeat constructor. exact IH. Qed.
Lemma repCA_length m : length (repCA m) = (2 * m)%nat.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repCA app length]. lia. Qed.
Lemma Tv_mod4 w : Tv w mod 4 = 0.
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [Tv]. rewrite pow4_S.
  replace (tdg x * (4 * p4 (length v)) + Tv v) with (Tv v + tdg x * p4 (length v) * 4) by lia.
  rewrite N.Div0.mod_add. exact IH.
Qed.
Lemma lowW_Tv w : NF w -> lowW (Tv w) (length w) = w.
Proof. intro H. exact (lowW_eq (length w) [] w H eq_refl). Qed.
Theorem cl_C n : forall M u, NF u -> okW (u ++ [pB] ++ repeat pD (S n)) ->
  length (u ++ [pB] ++ repeat pD (S n)) = M ->
  CL (S n) M (Tv (u ++ [pB] ++ repeat pD (S n))) /\
  ZF (S n) M (Tv (u ++ [pB] ++ repeat pD (S n))) = (u ++ repCA n) ++ [pB; pDp; pB].
Proof.
  induction n as [|n IH]; intros M u Hu Hok Hl.
  - set (w := u ++ [pB] ++ repeat pD 1) in *.
    assert (Hn : NF w) by (unfold w; apply NF_app; split; [exact Hu | repeat constructor]).
    cbn [CL ZF]. rewrite <- Hl, (lowW_Tv w Hn).
    split; [split; [apply Tv_mod4 | split; [pose proof (Tv_bnd w); lia | split; [exact Hok | exact I]]]|].
    unfold w, exitW. cbn [repeat repCA]. rewrite app_nil_r.
    replace (u ++ [pB] ++ [pD]) with ((u ++ [pB]) ++ [pD]) by (rewrite <- app_assoc; reflexivity).
    rewrite removelast_last, lastP_app, <- !app_assoc. reflexivity.
  - set (w := u ++ [pB] ++ repeat pD (S (S n))) in *.
    set (w' := (u ++ [pC; pA]) ++ [pB] ++ repeat pD (S n)).
    assert (Ew' : w' = u ++ [pC; pA; pB] ++ repeat pD (S (S n) - 1)).
    { unfold w'. rewrite <- app_assoc. replace (S (S n) - 1)%nat with (S n) by lia. reflexivity. }
    assert (Hn' : NF w').
    { unfold w'. apply NF_app; split; [apply NF_app; split; [exact Hu | repeat constructor]|].
      apply NF_app; split; [repeat constructor | apply NF_repD]. }
    assert (Hn : NF w).
    { unfold w. apply NF_app; split; [exact Hu|]. apply NF_app; split; [repeat constructor | apply NF_repD]. }
    assert (Hok' : okW w').
    { rewrite Ew'. apply (okW_xfer 4 u Hu ([pB] ++ repeat pD (S (S n)))); [lia| | |exact Hok|].
      - rewrite !length_app, !repeat_length. cbn [length]. replace (3 + (S (S n) - 1))%nat with (S (1 + S (S n))) by lia.
        rewrite LpN_S. lia.
      - apply valW_le4. lia.
      - cbn [app okW]. replace (S (S n) - 1)%nat with (S n) by lia. cbn [repeat].
        assert (O1 : okW (pD :: repeat pD n)) by exact (okW_repD (S n)).
        split; [split; [split; [exact O1 | exact I]|] | exact I].
        cbn [valW length]. rewrite !repeat_length.
        pose proof (okW_blk (pD :: repeat pD n) O1) as [B _]. cbn [length] in B. rewrite repeat_length in B.
        cbn [valW] in B. rewrite repeat_length in B. rewrite !LpN_S in *. cbn [offp] in *. pose proof (LpN_pos n). lia. }
    assert (Hl' : length w' = S M).
    { unfold w', w in *. rewrite !length_app, !repeat_length in *. cbn [length] in *. lia. }
    assert (ET : Tv w' + 2 * p4 (S (S n)) = 4 * Tv w).
    { unfold w', w. rewrite !Tv_app, !Tv_repD, !length_app, !repeat_length. cbn [Tv tdg length].
      rewrite !pow4_S. change (4 ^ N.of_nat 0) with 1. pose proof (p4_pos n). lia. }
    assert (ET' : 4 * Tv w - 2 * p4 (S (S n)) = Tv w') by lia.
    destruct (IH (S M) (u ++ [pC; pA]) ltac:(apply NF_app; split; [exact Hu | repeat constructor]) Hok' Hl') as [IC IZ].
    fold w' in IC, IZ.
    change (ZF (S (S n)) M (Tv w)) with (ZF (S n) (S M) (4 * Tv w - 2 * p4 (S (S n)))).
    rewrite ET'. split.
    + change (CL (S (S n)) M (Tv w)) with
        (Tv w mod 4 = 0 /\ Tv w < p4 (S M) /\ okW (lowW (Tv w) M) /\
         2 * p4 (S (S n)) <= 4 * Tv w /\ CL (S n) (S M) (4 * Tv w - 2 * p4 (S (S n)))).
      assert (EL : lowW (Tv w) M = w) by (rewrite <- Hl; apply lowW_Tv; exact Hn).
      rewrite ET', EL.
      split; [apply Tv_mod4|]. split; [pose proof (Tv_bnd w) as B; rewrite Hl in B; lia|]. split; [exact Hok|].
      split; [lia | exact IC].
    + rewrite IZ. cbn [repCA]. rewrite <- !app_assoc. reflexivity.
Qed.
Section Num.
Variables (p k0 jw t0 : nat) (x : N).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= jw)%nat.
Hypothesis Hp : (2 * k0 + jw <= p)%nat.
Hypothesis Hsz : 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0.
Hypothesis Hx4 : x mod 4 = 0.
Hypothesis Hdj : (x / p4 jw) mod 4 <> 3.
Hypothesis Hwj : okW (lowW (p4 t0 * x) (jw + t0)).
Definition Stage (t n M : nat) (T m : N) : Prop :=
  (t + n = p)%nat /\ M = (S p + t)%nat /\ T = p4 t * x + 2 * p4 (S n) + p4 (S (S n)) * m /\
  p4 M + p4 n <= T /\ T < p4 (S M).
Lemma x_div4 : exists y, x = 4 * y.
Proof. exists (x / 4). pose proof (N.div_mod x 4 ltac:(lia)). lia. Qed.
Lemma p4_mono a b : (a <= b)%nat -> p4 a <= p4 b.
Proof. intro H. apply N.pow_le_mono_r; lia. Qed.
Lemma p4_split a b : (a <= b)%nat -> p4 b = p4 a * p4 (b - a).
Proof. intro H. rewrite <- p4_add. f_equal. lia. Qed.
Lemma stage_mod4 t n M T m : Stage t n M T m -> T mod 4 = 0.
Proof.
  intros (_ & _ & -> & _). destruct x_div4 as [y Ey]. rewrite Ey, !pow4_S.
  replace (p4 t * (4 * y) + 2 * (4 * p4 n) + 4 * (4 * p4 n) * m) with ((p4 t * y + 2 * p4 n + 4 * p4 n * m) * 4) by lia.
  apply N.Div0.mod_mul.
Qed.
Lemma stage_next t n M T m : Stage t (S n) M T m ->
  2 * p4 (S n) <= 4 * T /\ Stage (S t) n (S M) (4 * T - 2 * p4 (S n)) (7 + 16 * m).
Proof.
  intros (Hs & HM & ET & Hlo & Hhi).
  pose proof (p4_pos n) as Hn. pose proof (p4_pos M) as HMp. pose proof (p4_pos t) as Htp.
  assert (Eb : p4 (S t) * x = 4 * (p4 t * x)) by (rewrite pow4_S; ring).
  assert (E4 : 4 * T = 4 * (p4 t * x) + 2 * p4 (S n) + p4 (S (S n)) * (7 + 16 * m) + 2 * p4 (S n)).
  { rewrite ET, !pow4_S. ring. }
  unfold Stage. rewrite Eb. clear ET Eb. rewrite !pow4_S in *.
  set (a := p4 n) in *. set (b := p4 t * x) in *. set (c := 4 * (4 * a) * (7 + 16 * m)) in *.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; lia.
Qed.
Lemma stage_D t n M T m : Stage t n M T m -> (k0 <= t)%nat -> (k0 <= n)%nat -> okW (lowW T M).
Proof.
  intros (Hs & HM & ET & _) Ht Hn.
  assert (Hd : N.divide (p4 (S k0)) T).
  { rewrite ET. destruct x_div4 as [y Ey]. rewrite Ey.
    rewrite (p4_split k0 t Ht), (p4_split (S k0) (S n) ltac:(lia)), (p4_split (S k0) (S (S n)) ltac:(lia)).
    rewrite (pow4_S k0).
    exists (p4 (t - k0) * y + 2 * p4 (S n - S k0) + p4 (S (S n) - S k0) * m). lia. }
  apply (okW_low T M k0 Hk0 ltac:(lia)).
  - rewrite (digit_D T k0 Hd). lia.
  - rewrite (lowW_D T k0 Hd). apply okW_repD.
  - subst M. pose proof Hsz. assert (N.of_nat (S p + t) <= N.of_nat (2 * p + 1)) by lia. lia.
Qed.
Lemma stage_W t n M T m : Stage t n M T m -> (t0 <= t)%nat -> (t < k0)%nat -> okW (lowW T M).
Proof.
  intros (Hs & HM & ET & _) Ht0 Ht.
  assert (Hjn : (S (jw + t) <= S n)%nat) by lia.
  set (R := 2 * p4 (S n - S (jw + t)) + p4 (S (S n) - S (jw + t)) * m).
  assert (ET2 : T = p4 t * x + R * p4 (S (jw + t))).
  { rewrite ET. unfold R. rewrite (p4_split (S (jw + t)) (S n) Hjn), (p4_split (S (jw + t)) (S (S n)) ltac:(lia)). lia. }
  apply (okW_low T M (jw + t) ltac:(lia) ltac:(lia)).
  - rewrite ET2, (pow4_S (jw + t)).
    replace (R * (4 * p4 (jw + t))) with (R * 4 * p4 (jw + t)) by lia.
    rewrite N.div_add by (pose proof (p4_pos (jw + t)); lia).
    replace (jw + t)%nat with (t + jw)%nat by lia. rewrite p4_add.
    rewrite N.Div0.div_mul_cancel_l by (pose proof (p4_pos t); lia).
    rewrite N.Div0.mod_add. exact Hdj.
  - rewrite lin3r20_jumpc.lowW_mod, ET2, N.Div0.mod_add, <- lin3r20_jumpc.lowW_mod.
    assert (Ea : (p4 t0 * x) mod 4 = 0) by (rewrite N.Div0.mul_mod, Hx4, N.mul_0_r; reflexivity).
    replace (p4 t * x) with (p4 (t - t0) * (p4 t0 * x))
      by (rewrite N.mul_assoc, <- p4_add; f_equal; f_equal; lia).
    replace (jw + t)%nat with ((jw + t0) + (t - t0))%nat by lia.
    rewrite (lowW_shift (p4 t0 * x) (jw + t0) (t - t0) Ea). apply okW_snocD; [apply NF_lowW | exact Hwj].
  - subst M. pose proof Hsz. pose proof (p4_mono k0 (jw + t) ltac:(lia)).
    assert (N.of_nat (S p + t) <= N.of_nat (2 * p + 1)) by lia. lia.
Qed.
Lemma stage_word t n M T m : Stage t n M T m -> (n < t)%nat ->
  exists u, NF u /\ lowW T M = u ++ [pB] ++ repeat pD n /\ Tv (u ++ [pB] ++ repeat pD n) = T.
Proof.
  intros HS Hnt. pose proof (stage_mod4 _ _ _ _ _ HS) as H4. destruct HS as (Hs & HM & ET & _ & Hhi).
  destruct (lowW_hi (M - S n) (S n) T) as [u Eu]. replace (M - S n + S n)%nat with M in Eu by lia.
  assert (Hd : N.divide (p4 (S n)) T).
  { rewrite ET. destruct x_div4 as [y Ey]. rewrite Ey, (p4_split n t ltac:(lia)), (pow4_S (S n)), (pow4_S n).
    exists (p4 (t - n) * y + 2 + 4 * m). lia. }
  assert (Edig : (T / p4 (S n)) mod 4 = 2).
  { rewrite ET. destruct x_div4 as [y Ey]. rewrite Ey, (p4_split (S n) t ltac:(lia)), (pow4_S (S n)).
    replace (p4 (S n) * p4 (t - S n) * (4 * y) + 2 * p4 (S n) + 4 * p4 (S n) * m)
      with ((2 + (p4 (t - S n) * y + m) * 4) * p4 (S n)) by ring.
    rewrite N.div_mul by (pose proof (p4_pos (S n)); lia).
    rewrite N.Div0.mod_add. reflexivity. }
  rewrite lowW_S, Edig, (lowW_D T n Hd) in Eu. change (pairOf 2) with pB in Eu.
  exists u. assert (HN : NF u) by (pose proof (NF_lowW T M) as H; rewrite Eu in H; apply NF_app in H; tauto).
  split; [exact HN|]. split; [exact Eu|].
  change ([pB] ++ repeat pD n) with (pB :: repeat pD n). rewrite <- Eu.
  pose proof (Tv_lowW T M) as E. rewrite H4, (N.mod_small _ _ Hhi) in E. lia.
Qed.
Lemma cl_WD d : forall n t M T m, (n = k0 + d)%nat -> (t0 <= t)%nat -> Stage t n M T m ->
  CL n M T /\ exists u, NF u /\ ZF n M T = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof.
  induction d as [|d IH]; intros n t M T m En Ht0 HS.
  -
    assert (Hnt : (n < t)%nat) by (destruct HS as (Hs & _); lia).
    destruct (stage_word _ _ _ _ _ HS Hnt) as (u & Hu & Eu & ETv).
    assert (Hok : okW (lowW T M)) by (apply (stage_D _ _ _ _ _ HS); lia).
    destruct n as [|n]; [lia|]. rewrite Eu in Hok.
    destruct (cl_C n M u Hu Hok ltac:(rewrite <- Eu; apply lowW_length)) as [HC HZ].
    rewrite ETv in HC, HZ. split; [exact HC|]. exists u. split; [exact Hu|].
    replace (k0 - 1)%nat with n by lia. exact HZ.
  - destruct n as [|n]; [lia|].
    destruct (stage_next _ _ _ _ _ HS) as [Hge HS'].
    destruct (IH n (S t) (S M) _ _ ltac:(lia) ltac:(lia) HS') as [HC' HZ'].
    assert (Hok : okW (lowW T M)).
    { destruct (Nat.lt_ge_cases t k0) as [Ht|Ht]; [exact (stage_W _ _ _ _ _ HS Ht0 Ht)|].
      apply (stage_D _ _ _ _ _ HS Ht). lia. }
    destruct n as [|n]; [lia|]. split.
    + change (CL (S (S n)) M T) with
        (T mod 4 = 0 /\ T < p4 (S M) /\ okW (lowW T M) /\
         2 * p4 (S (S n)) <= 4 * T /\ CL (S n) (S M) (4 * T - 2 * p4 (S (S n)))).
      split; [exact (stage_mod4 _ _ _ _ _ HS)|]. split; [destruct HS as (_ & _ & _ & _ & H); exact H|].
      split; [exact Hok|]. split; [exact Hge | exact HC'].
    + exact HZ'.
Qed.
Theorem cl_from t n M T m : Stage t n M T m -> (t0 <= t)%nat -> (k0 <= n)%nat ->
  CL n M T /\ exists u, NF u /\ ZF n M T = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof. intros HS Ht Hn. exact (cl_WD (n - k0) n t M T m ltac:(lia) Ht HS). Qed.
End Num.
Lemma stage0 p x : x < 2 * p4 (S p) -> Stage p x 0 p (S p) (x + 2 * p4 (S p)) 0.
Proof.
  intro Hxlt. split; [lia|]. split; [lia|]. split; [cbn [N.of_nat]; rewrite N.pow_0_r; lia|].
  pose proof (p4_pos p). rewrite !pow4_S in *. lia.
Qed.
Theorem cl_main p k0 jw x : (1 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat ->
  4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 -> x mod 4 = 0 -> (x / p4 jw) mod 4 <> 3 -> okW (lowW x jw) ->
  x < 2 * p4 (S p) ->
  CL p (S p) (x + 2 * p4 (S p)) /\
  exists u, NF u /\ ZF p (S p) (x + 2 * p4 (S p)) = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof.
  intros Hk0 Hkj Hp Hsz Hx4 Hdj Hwj Hxlt.
  apply (cl_from p k0 jw 0 x Hk0 Hkj Hp Hsz Hx4 Hdj) with (t := 0%nat) (m := 0); [| exact (stage0 p x Hxlt) | lia | lia].
  cbn [N.of_nat]. rewrite N.pow_0_r, N.mul_1_l, Nat.add_0_r. exact Hwj.
Qed.
Theorem cl_main1 p k0 jw x : (1 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat ->
  4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 -> x mod 4 = 0 -> (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  x < 2 * p4 (S p) ->
  let T1 := 4 * (x + 2 * p4 (S p)) - 2 * p4 p in
  2 * p4 p <= 4 * (x + 2 * p4 (S p)) /\ CL (p - 1) (S (S p)) T1 /\
  exists u, NF u /\ ZF (p - 1) (S (S p)) T1 = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof.
  intros Hk0 Hkj Hp Hsz Hx4 Hdj Hwj Hxlt T1.
  destruct p as [|p']; [lia|].
  destruct (stage_next (S p') k0 jw x Hk0 Hkj Hp Hsz Hx4 Hdj 0 p' (S (S p')) _ 0 (stage0 (S p') x Hxlt)) as [Hge HS].
  split; [exact Hge|]. replace (S p' - 1)%nat with p' by lia.
  apply (cl_from (S p') k0 jw 1 x Hk0 Hkj Hp Hsz Hx4 Hdj) with (t := 1%nat) (m := 7 + 16 * 0); [| exact HS | lia | lia].
  change (p4 1) with 4. exact Hwj.
Qed.
