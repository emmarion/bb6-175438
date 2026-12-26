From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e22_climb.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Num.
Variables (p k0 jw t0 : nat) (x : N).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= jw)%nat.
Hypothesis Hp : (2 * k0 + jw <= p)%nat.
Hypothesis Hsz : 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0.
Hypothesis Hx4 : x mod 4 = 0.
Hypothesis Hdj : (x / p4 jw) mod 4 <> 3.
Hypothesis Hwj : okW (lowW (p4 t0 * x) (jw + t0)).
Definition WideStage (t n M : nat) (T m : N) : Prop :=
  (t + n = p)%nat /\ M = (S p + t)%nat /\ T = p4 t * x + 2 * p4 (S n) + p4 (S (S n)) * m /\
  p4 n <= T /\ T < p4 (S M).
Lemma x_div4 : exists y, x = 4 * y.
Proof. exists (x / 4). pose proof (N.div_mod x 4 ltac:(lia)). lia. Qed.
Local Lemma p4_mono a b : (a <= b)%nat -> p4 a <= p4 b.
Proof. intro H. apply N.pow_le_mono_r; lia. Qed.
Local Lemma p4_split a b : (a <= b)%nat -> p4 b = p4 a * p4 (b - a).
Proof. intro H. rewrite <- p4_add. f_equal. lia. Qed.
Lemma wide_mod4 t n M T m : WideStage t n M T m -> T mod 4 = 0.
Proof.
  intros (_ & _ & -> & _). destruct x_div4 as [y Ey]. rewrite Ey, !pow4_S.
  replace (p4 t * (4 * y) + 2 * (4 * p4 n) + 4 * (4 * p4 n) * m) with ((p4 t * y + 2 * p4 n + 4 * p4 n * m) * 4) by lia.
  apply N.Div0.mod_mul.
Qed.
Lemma wide_next t n M T m : WideStage t (S n) M T m ->
  2 * p4 (S n) <= 4 * T /\ WideStage (S t) n (S M) (4 * T - 2 * p4 (S n)) (7 + 16 * m).
Proof.
  intros (Hs & HM & ET & Hlo & Hhi).
  pose proof (p4_pos n) as Hn. pose proof (p4_pos M) as HMp. pose proof (p4_pos t) as Htp.
  assert (Eb : p4 (S t) * x = 4 * (p4 t * x)) by (rewrite pow4_S; ring).
  assert (E4 : 4 * T = 4 * (p4 t * x) + 2 * p4 (S n) + p4 (S (S n)) * (7 + 16 * m) + 2 * p4 (S n)).
  { rewrite ET, !pow4_S. ring. }
  unfold WideStage. rewrite Eb. clear ET Eb. rewrite !pow4_S in *.
  set (a := p4 n) in *. set (b := p4 t * x) in *. set (c := 4 * (4 * a) * (7 + 16 * m)) in *.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; lia.
Qed.
Lemma wide_D t n M T m : WideStage t n M T m -> (k0 <= t)%nat -> (k0 <= n)%nat -> okW (lowW T M).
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
Lemma wide_W t n M T m : WideStage t n M T m -> (t0 <= t)%nat -> (t < k0)%nat -> okW (lowW T M).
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
Lemma wide_word t n M T m : WideStage t n M T m -> (n < t)%nat ->
  exists u, NF u /\ lowW T M = u ++ [pB] ++ repeat pD n /\ Tv (u ++ [pB] ++ repeat pD n) = T.
Proof.
  intros HS Hnt. pose proof (wide_mod4 _ _ _ _ _ HS) as H4. destruct HS as (Hs & HM & ET & _ & Hhi).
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
Lemma wide_WD d : forall n t M T m, (n = k0 + d)%nat -> (t0 <= t)%nat -> WideStage t n M T m ->
  CL n M T /\ exists u, NF u /\ ZF n M T = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof.
  induction d as [|d IH]; intros n t M T m En Ht0 HS.
  -
    assert (Hnt : (n < t)%nat) by (destruct HS as (Hs & _); lia).
    destruct (wide_word _ _ _ _ _ HS Hnt) as (u & Hu & Eu & ETv).
    assert (Hok : okW (lowW T M)) by (apply (wide_D _ _ _ _ _ HS); lia).
    destruct n as [|n]; [lia|]. rewrite Eu in Hok.
    destruct (cl_C n M u Hu Hok ltac:(rewrite <- Eu; apply lowW_length)) as [HC HZ].
    rewrite ETv in HC, HZ. split; [exact HC|]. exists u. split; [exact Hu|].
    replace (k0 - 1)%nat with n by lia. exact HZ.
  - destruct n as [|n]; [lia|].
    destruct (wide_next _ _ _ _ _ HS) as [Hge HS'].
    destruct (IH n (S t) (S M) _ _ ltac:(lia) ltac:(lia) HS') as [HC' HZ'].
    assert (Hok : okW (lowW T M)).
    { destruct (Nat.lt_ge_cases t k0) as [Ht|Ht]; [exact (wide_W _ _ _ _ _ HS Ht0 Ht)|].
      apply (wide_D _ _ _ _ _ HS Ht). lia. }
    destruct n as [|n]; [lia|]. split.
    + change (CL (S (S n)) M T) with
        (T mod 4 = 0 /\ T < p4 (S M) /\ okW (lowW T M) /\
         2 * p4 (S (S n)) <= 4 * T /\ CL (S n) (S M) (4 * T - 2 * p4 (S (S n)))).
      split; [exact (wide_mod4 _ _ _ _ _ HS)|]. split; [destruct HS as (_ & _ & _ & _ & H); exact H|].
      split; [exact Hok|]. split; [exact Hge | exact HC'].
    + exact HZ'.
Qed.
Theorem wide_from t n M T m : WideStage t n M T m -> (t0 <= t)%nat -> (k0 <= n)%nat ->
  CL n M T /\ exists u, NF u /\ ZF n M T = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof. intros HS Ht Hn. exact (wide_WD (n - k0) n t M T m ltac:(lia) Ht HS). Qed.
End Num.
