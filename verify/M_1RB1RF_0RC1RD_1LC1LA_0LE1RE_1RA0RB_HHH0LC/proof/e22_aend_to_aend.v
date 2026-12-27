(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb d28_to_d44_partial d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval
 e17_to_e19_step m1_to_m2_reent.
From L3 Require lin3e19_can.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e22_climb.
Import lin3k_phi lin3b1_jump lin3r14_win lin3r20_round lin3r20_jumpc lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_val lin3e19_step lin3e19_can.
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
Section Climb.
Variables (p M0 k0 jw t0 : nat) (x : N).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= jw)%nat.
Hypothesis Hp : (2 * k0 + jw <= p)%nat.
Hypothesis HjM : (jw <= M0)%nat.
Hypothesis Hsz : 4 * N.of_nat (M0 + p) + 7 <= p4 k0.
Hypothesis Hx4 : x mod 4 = 0.
Hypothesis Hdj : (x / p4 jw) mod 4 <> 3.
Hypothesis Hwj : okW (lowW (p4 t0 * x) (jw + t0)).
Definition ClimbAt (t n M : nat) (T : N) : Prop :=
  (t + n = p)%nat /\ M = (M0 + t)%nat /\ T < p4 (S M) /\
  exists a b, T + p4 (S (S n)) * a = p4 t * x + 2 * p4 (S n) + p4 (S (S n)) * b.
Lemma climb_next t n M T : ClimbAt t (S n) M T -> 8 * p4 (S n) <= 15 * T ->
  2 * p4 (S n) <= 4 * T /\ ClimbAt (S t) n (S M) (4 * T - 2 * p4 (S n)) /\ 8 * p4 n <= 15 * (4 * T - 2 * p4 (S n)).
Proof.
  intros (Hs & HM & U & a & b & E) L. unfold ClimbAt. rewrite !pow4_S in *.
  split; [clear - L; lia|]. split; [|clear - L; lia]. split; [clear - Hs; lia|]. split; [clear - HM; lia|]. split; [clear - U L; lia|].
  exists (16 * a), (7 + 16 * b).
  replace (4 * p4 t * x) with (4 * (p4 t * x)) by ring.
  replace (4 * (4 * p4 n) * (16 * a)) with (4 * (4 * (4 * (4 * p4 n)) * a)) by ring.
  replace (4 * (4 * p4 n) * (7 + 16 * b)) with (112 * p4 n + 4 * (4 * (4 * (4 * p4 n)) * b)) by ring.
  clear - E L. lia.
Qed.
Lemma climb_tail t n M T : ClimbAt t n M T -> exists u v, T + u * p4 (S n) = p4 t * x + v * p4 (S n).
Proof. intros (_ & _ & _ & a & b & E). exists (4 * a), (2 + 4 * b). rewrite (pow4_S (S n)) in E. clear - E. lia. Qed.
Lemma climb_mod t n M T m : ClimbAt t n M T -> (m <= S n)%nat -> T mod p4 m = (p4 t * x) mod p4 m.
Proof.
  intros H J. destruct (climb_tail _ _ _ _ H) as (u & v & E). destruct (p4_div m (S n) J) as [c C].
  rewrite C, !N.mul_assoc in E. rewrite <- (N.Div0.mod_add T (u * c)), E, N.Div0.mod_add. reflexivity.
Qed.
Lemma climb_zero t m : (m <= S t)%nat -> (p4 t * x) mod p4 m = 0.
Proof.
  intro J. destruct (p4_div m (S t) J) as [c C]. rewrite pow4_S in C.
  pose proof (N.div_mod x 4 ltac:(clear; lia)) as D. rewrite Hx4, N.add_0_r in D. rewrite D.
  replace (p4 t * (4 * (x / 4))) with (4 * p4 t * (x / 4)) by ring. rewrite C.
  replace (c * p4 m * (x / 4)) with (c * (x / 4) * p4 m) by ring. apply N.Div0.mod_mul.
Qed.
Lemma climb_mod4 t n M T : ClimbAt t n M T -> T mod 4 = 0.
Proof. intro H. change 4 with (p4 1). rewrite (climb_mod t n M T 1 H), climb_zero by (clear; lia). reflexivity. Qed.
Lemma climb_D t n M T : ClimbAt t n M T -> (k0 <= t)%nat -> (k0 <= n)%nat -> okW (lowW T M).
Proof.
  intros H Ht Hn. pose proof (climb_mod t n M T (S k0) H ltac:(clear - Hn; lia)) as D. rewrite climb_zero in D by (clear - Ht; lia).
  apply N.Div0.mod_divides in D as [c D]. assert (Hd : N.divide (p4 (S k0)) T) by (exists c; rewrite D; ring). destruct H as (Hs & HM & _).
  apply (okW_low T M k0 Hk0); [clear - HM HjM Hkj; lia| | |].
  - rewrite (digit_D T k0 Hd). clear; lia.
  - rewrite (lowW_D T k0 Hd). apply okW_repD.
  - clear - HM Hs Hsz. lia.
Qed.
Lemma climb_W t n M T : ClimbAt t n M T -> (t0 <= t)%nat -> (t < k0)%nat -> okW (lowW T M).
Proof.
  intros H Ht0 Ht. pose proof (climb_mod t n M T (S (jw + t)) H) as Eq. destruct H as (Hs & HM & _).
  specialize (Eq ltac:(clear - Hp Hs Ht; lia)).
  apply (okW_low T M (jw + t)); [clear - Hkj Hk0; lia|clear - HM HjM; lia| | |].
  - rewrite <- (digit_mod T (jw + t) (S (jw + t))) by (clear; lia). change (4 ^ N.of_nat (S (jw + t))) with (p4 (S (jw + t))).
    rewrite Eq, digit_mod by (clear; lia). rewrite Nat.add_comm, p4_add.
    rewrite N.Div0.div_mul_cancel_l by (pose proof (p4_pos t) as P; clear - P; lia). exact Hdj.
  - rewrite lin3r20_jumpc.lowW_mod, Eq, <- lin3r20_jumpc.lowW_mod.
    assert (Ea : (p4 t0 * x) mod 4 = 0) by (rewrite N.Div0.mul_mod, Hx4, N.mul_0_r; reflexivity).
    replace (p4 t * x) with (p4 (t - t0) * (p4 t0 * x)) by (rewrite N.mul_assoc, <- p4_add; replace (t - t0 + t0)%nat with t by (clear - Ht0; lia); reflexivity).
    replace (jw + t)%nat with ((jw + t0) + (t - t0))%nat by (clear - Ht0; lia).
    rewrite (lowW_shift (p4 t0 * x) (jw + t0) (t - t0) Ea). apply okW_snocD; [apply NF_lowW | exact Hwj].
  - assert (D : p4 k0 <= p4 (jw + t)) by (apply N.pow_le_mono_r; clear - Hkj; lia). clear - D HM Hs Hsz. lia.
Qed.
Lemma climb_word t n M T : ClimbAt t n M T -> (n < t)%nat ->
  exists u, NF u /\ lowW T M = u ++ [pB] ++ repeat pD n /\ Tv (u ++ [pB] ++ repeat pD n) = T.
Proof.
  intros HS J. pose proof (climb_mod4 _ _ _ _ HS) as H4. pose proof (climb_mod _ _ _ _ (S n) HS (le_n _)) as D0.
  rewrite climb_zero in D0 by (clear - J; lia). pose proof (climb_zero t (S (S n)) ltac:(clear - J; lia)) as Z.
  destruct HS as (Hs & HM & U & a & b & E).
  apply N.Div0.mod_divides in D0 as [d D0]. apply N.Div0.mod_divides in Z as [z Z]. rewrite Z, D0, (pow4_S (S n)) in E.
  pose proof (p4_pos (S n)) as Q.
  assert (Edig : (T / p4 (S n)) mod 4 = 2).
  { assert (F : d + a * 4 = 2 + (z + b) * 4) by (apply (N.mul_cancel_l _ _ (p4 (S n))); [clear - Q; lia|rewrite <- (N.mul_1_r (p4 (S n))) in E at 1; clear - E; lia]).
    rewrite D0, N.mul_comm, N.div_mul by (clear - Q; lia). rewrite <- (N.Div0.mod_add d a), F, N.Div0.mod_add. reflexivity. }
  assert (Hd : N.divide (p4 (S n)) T) by (exists d; rewrite D0; ring).
  destruct (lowW_hi (M - S n) (S n) T) as [u Eu]. replace (M - S n + S n)%nat with M in Eu by (clear - HM Hs J HjM Hkj Hk0 Hp; lia).
  rewrite lowW_S, Edig, (lowW_D T n Hd) in Eu. change (pairOf 2) with pB in Eu.
  exists u. assert (HN : NF u) by (pose proof (NF_lowW T M) as H; rewrite Eu in H; apply NF_app in H; tauto).
  split; [exact HN|]. split; [exact Eu|].
  change ([pB] ++ repeat pD n) with (pB :: repeat pD n). rewrite <- Eu.
  pose proof (Tv_lowW T M) as F. rewrite H4, (N.mod_small _ _ U) in F. clear - F; lia.
Qed.
Theorem climb_from t n M T : ClimbAt t n M T -> 8 * p4 n <= 15 * T -> (t0 <= t)%nat -> (k0 <= n)%nat ->
  CL n M T /\ exists u, NF u /\ ZF n M T = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof.
  intros HS L Ht Hn. remember (n - k0)%nat as d eqn:Ed. assert (En : n = (k0 + d)%nat) by (clear - Ed Hn; lia). clear Ed Hn.
  revert n t M T En Ht HS L. induction d as [|d IH]; intros n t M T En Ht0 HS L.
  - assert (Hnt : (n < t)%nat) by (destruct HS as (Hs & _); clear - En Hk0 Hkj Hp Hs; lia).
    destruct (climb_word _ _ _ _ HS Hnt) as (u & Hu & Eu & ETv).
    assert (Hok : okW (lowW T M)) by (apply (climb_D _ _ _ _ HS); clear - En Hnt; lia).
    destruct n as [|n]; [clear - En Hk0; lia|]. rewrite Eu in Hok.
    destruct (cl_C n M u Hu Hok ltac:(rewrite <- Eu; apply lowW_length)) as [HC HZ].
    rewrite ETv in HC, HZ. split; [exact HC|]. exists u. split; [exact Hu|]. replace (k0 - 1)%nat with n by (clear - En; lia). exact HZ.
  - destruct n as [|[|n]]; [clear - En; lia|clear - En Hk0; lia|].
    destruct (climb_next _ _ _ _ HS L) as (Hge & HS' & L').
    destruct (IH (S n) (S t) (S M) _ ltac:(clear - En; lia) ltac:(clear - Ht0; lia) HS' L') as [HC' HZ'].
    split; [|exact HZ'].
    change (T mod 4 = 0 /\ T < p4 (S M) /\ okW (lowW T M) /\ 2 * p4 (S (S n)) <= 4 * T /\ CL (S n) (S M) (4 * T - 2 * p4 (S (S n)))).
    split; [exact (climb_mod4 _ _ _ _ HS)|]. split; [exact (proj1 (proj2 (proj2 HS)))|]. split; [|exact (conj Hge HC')].
    destruct (Nat.lt_ge_cases t k0) as [G|G]; [exact (climb_W _ _ _ _ HS Ht0 G)|apply (climb_D _ _ _ _ HS G); clear - En; lia].
Qed.
End Climb.
Lemma climb0 p x : x < 2 * p4 (S p) -> ClimbAt p (S p) x 0 p (S p) (x + 2 * p4 (S p)) /\ 8 * p4 p <= 15 * (x + 2 * p4 (S p)).
Proof.
  intro H. unfold ClimbAt. rewrite !pow4_S in *. change (p4 0) with 1. split; [|lia].
  split; [lia|]. split; [lia|]. split; [lia|]. exists 0, 0. lia.
Qed.
Theorem cl_main p k0 jw x : (1 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat ->
  4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 -> x mod 4 = 0 -> (x / p4 jw) mod 4 <> 3 -> okW (lowW x jw) ->
  x < 2 * p4 (S p) ->
  CL p (S p) (x + 2 * p4 (S p)) /\
  exists u, NF u /\ ZF p (S p) (x + 2 * p4 (S p)) = (u ++ repCA (k0 - 1)) ++ [pB; pDp; pB].
Proof.
  intros Hk0 Hkj Hp Hsz Hx4 Hdj Hwj Hxlt.
  destruct (climb0 p x Hxlt) as [HS L].
  apply (climb_from p (S p) k0 jw 0 x Hk0 Hkj Hp ltac:(lia) ltac:(lia) Hx4 Hdj) with (t := 0%nat); [| exact HS | exact L | lia | lia].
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
  destruct (climb0 (S p') x Hxlt) as [HS0 L0]. destruct (climb_next _ _ _ _ _ _ _ HS0 L0) as (Hge & HS & L).
  split; [exact Hge|]. replace (S p' - 1)%nat with p' by lia.
  apply (climb_from (S p') (S (S p')) k0 jw 1 x Hk0 Hkj Hp ltac:(lia) ltac:(lia) Hx4 Hdj) with (t := 1%nat); [| exact HS | exact L | lia | lia].
  change (p4 1) with 4. exact Hwj.
Qed.
End lin3e22_climb.

Module lin3e22_aend.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d28_dd lin3r19_jump lin3r20_round lin3r20_jumpc
 lin3s7_blk lin3r13_psi lin3e9_unit lin3e15_psi lin3e15_cross lin3e17_word lin3e17_abs lin3e17_val lin3e17_law lin3e17_ddj lin3e17_bval lin3e19_can
 lin3m2_ahalf lin3e22_climb.
Lemma shp_app u : forall v d, shp d (u ++ v) = shp d u ++ shp (lastlo d u) v.
Proof. induction u as [|x u IH]; intros v d; [reflexivity|]. cbn [app shp lastlo]. rewrite IH. reflexivity. Qed.
Lemma lastlo_app u : forall v d, lastlo d (u ++ v) = lastlo (lastlo d u) v.
Proof. induction u as [|x u IH]; intros v d; [reflexivity|]. cbn [app lastlo]. apply IH. Qed.
Fixpoint repCD (m : nat) : list ps := match m with O => [] | S m' => [pC; pD] ++ repCD m' end.
Lemma repCD_length m : length (repCD m) = (2 * m)%nat.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repCD app length]. lia. Qed.
Lemma shp_repCA0 m : shp 0 (repCA m) = repCD m /\ lastlo 0 (repCA m) = 0%nat.
Proof. induction m as [|m [IH1 IH2]]; [split; reflexivity|]. cbn [repCA repCD app shp lastlo plo phi_ mkp]. rewrite IH1, IH2. split; reflexivity. Qed.
Lemma shp_repCA m d : shp d (repCA (S m)) = [mkp d 0; pD] ++ repCD m /\ lastlo d (repCA (S m)) = 0%nat.
Proof.
  destruct (shp_repCA0 m) as [E1 E2]. cbn [repCA app shp lastlo plo phi_]. rewrite E1, E2. split; reflexivity.
Qed.
Definition lowE : list ps := [pC; pD; pC; pD; pC; pDp].
Lemma wE_shape hb u m : wEof hb (u ++ repCA (S m)) =
  (shp (hdd hb) u ++ [mkp (lastlo (hdd hb) u) 0; pD]) ++ (repCD m ++ lowE).
Proof.
  unfold wEof. rewrite shp_app, lastlo_app. destruct (shp_repCA m (lastlo (hdd hb) u)) as [E1 E2]. rewrite E1, E2.
  rewrite <- !app_assoc. reflexivity.
Qed.
Lemma okGS_CD m : forall v l sl, okGS v = Some (l, sl) -> l <= 2 * sl + 1 ->
  exists l' sl', okGS (repCD m ++ v) = Some (l', sl') /\ l' <= 2 * sl' + 1.
Proof.
  induction m as [|m IH]; intros v l sl E H; [exists l, sl; split; assumption|].
  destruct (IH v l sl E H) as (l' & sl' & E' & H').
  cbn [repCD app okGS]. rewrite E'. cbn [okG1]. eexists _, _. split; [reflexivity|]. lia.
Qed.
Lemma p4_le a b : (a <= b)%nat -> p4 a <= p4 b.
Proof. intro H. apply N.pow_le_mono_r; lia. Qed.
Lemma LpN_ge k : p4 k <= LpN k.
Proof. pose proof (lin3e0_fastphi.LpN_q k) as E. rewrite pow4_S in E. pose proof (p4_pos k). lia. Qed.
Theorem okG_wE hb u m : NF u -> 2 * N.of_nat (length u + 2) + 1 <= LpN (2 * m + 6) ->
  okG (wEof hb (u ++ repCA (S m))).
Proof.
  intros Hu Hsz. rewrite wE_shape.
  assert (E0 : okGS lowE = Some (5461, 4000)) by reflexivity.
  destruct (okGS_CD m lowE _ _ E0 ltac:(lia)) as (l' & sl' & E' & H').
  destruct (okGS_ok _ _ _ E') as (_ & _ & El & _).
  assert (Ll : length (repCD m ++ lowE) = (2 * m + 6)%nat).
  { rewrite length_app, repCD_length. reflexivity. }
  rewrite Ll in El.
  apply (okGS_ext_okG _ _ l' sl'); [| exact E' |].
  - apply NF_app. split; [apply shp_NF|].
    constructor; [destruct (lastlo (hdd hb) u); reflexivity|]. constructor; [reflexivity | constructor].
  - rewrite length_app, shp_length. cbn [length]. replace (length u + 2)%nat with (length u + 2)%nat in Hsz by lia.
    assert (N.of_nat (length u + 2) = N.of_nat (length u + 2)) by reflexivity. lia.
Qed.
Lemma absQ_G p G : (1 <= p)%nat -> absQ G (dtsN p) = G + 4 + qK (p - 1).
Proof.
  intro Hp. destruct p as [|p]; [lia|]. cbn [dtsN absQ]. rewrite lin3e0_fastphi.LpF_eq, absQ_dts.
  replace (S p - 1)%nat with p by lia. reflexivity.
Qed.
Lemma absT_G p (T : Z) G : (1 <= p)%nat ->
  absT T G (dtsN p) = (4 ^ Z.of_nat p * (T - Z.of_N (G - 2) + 6 * Z.of_N (LpN p) - 6) - cK p)%Z.
Proof.
  intro Hp. rewrite <- (absT_dts p). destruct p as [|p]; [lia|]. cbn [dtsN absT]. f_equal.
  pose proof (LpN_pos (S p)). lia.
Qed.
Lemma p16 p : (16 ^ Z.of_nat p = 4 ^ Z.of_nat p * 4 ^ Z.of_nat p)%Z.
Proof. change 16%Z with (4 * 4)%Z. rewrite Z.pow_mul_l. reflexivity. Qed.
Lemma absT_closed p (T : Z) G : (1 <= p)%nat ->
  (15 * absT T G (dtsN p) = 15 * 4 ^ Z.of_nat p * (T - Z.of_N (G - 2)) - 8 * 16 ^ Z.of_nat p + 8)%Z.
Proof.
  intro Hp. rewrite (absT_G p T G Hp). pose proof (cK_closed p) as EK. pose proof (LpN_Z p) as EL.
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia. rewrite (p16 p) in *.
  set (a := (4 ^ Z.of_nat p)%Z) in *. set (L := Z.of_N (LpN p)) in *. set (T0 := (T - Z.of_N (G - 2))%Z).
  clearbody a L T0. nia.
Qed.
Lemma cellsW_le3 w : cellsW w <= 3 * N.of_nat (length w).
Proof. induction w as [|x v IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Lemma qK_ge p : 6 * p4 p <= qK p + 6.
Proof. destruct p as [|p]; [cbn; lia|]. cbn [qK]. pose proof (LpN_ge (S p)). lia. Qed.
Lemma rnd_ad u : NF u -> rnd (u ++ [pA; pDp; pDp]) = (u ++ [pB; pB; pB], false, true).
Proof. intros Hu. unfold rnd. apply (rndc_NF_nc u Hu). reflexivity. Qed.
Theorem cont_ad hb u H l n rr : NF u -> 4 <= H ->
  cfgR l n (reg hb (u ++ [pA; pDp])) (tc t1 *> [S0]^^2 *> [S1]^^6 *> [S0]^^(N.to_nat H) *> rr) -[tm]->+
  cfgR l (3 + n) (reg hb (u ++ [pB; pB; pB])) (tc t1 *> [S0]^^(N.to_nat (H - 4)) *> rr).
Proof.
  intros Hu HH. rewrite (lpow_split 4 H) by exact HH.
  assert (Hnb : ~ In pBp (u ++ [pA; pDp])).
  { intro Hi. apply in_app_or in Hi as [Hi|[Hi|[Hi|[]]]]; [exact (NF_noBp u Hu Hi)|discriminate|discriminate]. }
  pose proof (wcontact [hdd hb] (u ++ [pA; pDp]) l n ([S0]^^(N.to_nat (H - 4)) *> rr) (hdd_le hb) Hnb) as R.
  rewrite <- app_assoc in R. cbn [app] in R. specialize (R _ _ _ (rnd_ad u Hu)).
  exact R.
Qed.
Lemma okG_ad u : NF u -> okG (u ++ [pA; pDp]) ->
  okG (u ++ [pB; pB; pB]) /\ length (u ++ [pB; pB; pB]) = S (length (u ++ [pA; pDp])).
Proof.
  intros Hu Hok.
  assert (H0 : okG [pB; pB; pB] /\ idx [pB; pB; pB] <= 4 * idx [pA; pDp] + 7 /\ fex [pA; pDp] <= valW [pA; pDp]).
  { vm_compute. repeat split; try discriminate; exact I. }
  destruct H0 as (A & B & C).
  destruct (okG_ext [pA; pDp] [pB; pB; pB] A eq_refl B C u Hu Hok) as (K1 & _ & K3). split; assumption.
Qed.
Lemma Ev_ad u : NF u -> Ev (u ++ [pB; pB; pB]) = (4 * Ev (u ++ [pA; pDp]) - 8)%Z.
Proof.
  intros Hu. rewrite !(Ev_app u) by exact Hu.
  assert (E : Ev [pB; pB; pB] = (4 * Ev [pA; pDp] - 8)%Z) by reflexivity.
  rewrite E. cbn [length]. rewrite (Nat2Z.inj_succ 2), Z.pow_succ_r by lia. lia.
Qed.
Lemma cells_ad u : cellsW (u ++ [pB; pB; pB]) = cellsW (u ++ [pA; pDp]) + 3.
Proof. rewrite !cellsW_app'. cbn [cellsW ccl]. lia. Qed.
Theorem mark_ad P hb w u G (h : nat) l n rr : okG w -> length w = P -> (2 <= P)%nat -> 1 <= idx w ->
  6 <= G -> (4 <= h)%nat -> NF u -> okG (u ++ [pA; pDp]) -> length (u ++ [pA; pDp]) = P ->
  Ev (u ++ [pA; pDp]) = (Ev w - Z.of_N (G - 2))%Z ->
  exists n', N.of_nat n' + cellsW (u ++ [pB; pB; pB]) = N.of_nat n + cellsW w + G + 4 /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^h *> rr) -[tm]->+
    cfgR l n' (reg hb (u ++ [pB; pB; pB])) (tc t1 *> [S0]^^(h - 4) *> rr).
Proof.
  intros Hw Lw HP H1 HG Hh Hu Hok Hl HE.
  assert (I3 := idx3 w (okG_fex w Hw)). rewrite Lw in I3.
  set (X := u ++ [pA; pDp]) in *.
  assert (H1X : 1 <= idx X).
  { pose proof (idx_app_ge u [pA; pDp] Hu) as Hi. fold X in Hi.
    assert (E : idx [pA; pDp] = 17) by reflexivity. lia. }
  destruct (wjump P hb w X (G - 2) G l n (mk6 *> [S0]^^(N.to_nat (N.of_nat h)) *> rr) Hw Hok Lw Hl H1 H1X
              ltac:(lia) ltac:(lia) ltac:(lia)) as [Hle Rj].
  replace (G - (G - 2)) with 2 in Rj by lia.
  pose proof (cont_ad hb u (N.of_nat h) l (3 * N.to_nat (idx w - idx X) + n) rr Hu ltac:(lia)) as Rc.
  fold X in Rc.
  assert (I3X := idx3 X (okG_fex X Hok)). rewrite Hl in I3X.
  exists (3 + (3 * N.to_nat (idx w - idx X) + n))%nat. split.
  - rewrite (cells_ad u). fold X. lia.
  - rewrite Nat2N.id in Rj, Rc. replace (N.to_nat (N.of_nat h - 4)) with (h - 4)%nat in Rc by lia.
    eapply evstep_progress_trans; [exact Rj|]. exact Rc.
Qed.
Definition AEndOut (p : nat) (hb : bool) (w : list ps) (G : N) (n : nat) (g : N) (l rr : side) : Prop :=
  exists u nE,
    NF u /\ length u = (2 * p - 2)%nat /\ okG (wEof hb u) /\
    Ev (u ++ [pB; pDp; pB]) = absT (Ev w) G (dtsN p) /\
    nE + cellsW (wEof hb u) = N.of_nat n + cellsW w + absQ G (dtsN p) + 7 + N.of_nat (hdd hb) /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN p)) (Dd *> [S0]^^(N.to_nat g) *> rr))
      -[tm]->+
    cfgR l (N.to_nat nE) (enc (fst (phiFN (FE (2 * p + 4) tE) (idx (wEof hb u))))) (tc tE *> [S0]^^(N.to_nat (g - 4)) *> rr).
Lemma tail_run p k0 hb u0 (n1 : nat) g l rr : (2 <= k0)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 -> NF u0 ->
  length ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB]) = (S p + p)%nat -> 62 <= N.of_nat n1 -> 4100 <= g ->
  let u := u0 ++ repCA (k0 - 1) in
  NF u /\ length u = (2 * p - 2)%nat /\ okG (wEof hb u) /\
  cfgR l n1 (reg hb (u ++ [pB; pDp; pB])) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+
  cfgR l (N.to_nat (N.of_nat n1 + 9)) (enc (fst (phiFN (FE (2 * p + 4) tE) (idx (wEof hb u)))))
       (tc tE *> [S0]^^(N.to_nat (g - 4)) *> rr).
Proof.
  intros Hk0 Hsz Hu0 LZ Hn1 Hg u.
  assert (Lu : length u = (2 * p - 2)%nat /\ (1 <= p)%nat).
  { rewrite length_app in LZ. cbn [length] in LZ. unfold u. lia. }
  destruct Lu as [Lu Hp1].
  assert (Hu : NF u) by (apply NF_app; split; [exact Hu0 | apply NF_repCA]).
  assert (HE : okG (wEof hb u)).
  { unfold u. replace (k0 - 1)%nat with (S (k0 - 2)) by lia. apply okG_wE; [exact Hu0|].
    unfold u in Lu. rewrite length_app, repCA_length in Lu.
    pose proof (LpN_ge (2 * (k0 - 2) + 6)) as B1.
    assert (Hle : (k0 <= 2 * (k0 - 2) + 6)%nat) by lia.
    pose proof (p4_le k0 (2 * (k0 - 2) + 6)%nat Hle) as B2.
    assert (N.of_nat (length u0 + 2) <= N.of_nat (2 * p + 1)) by lia. lia. }
  split; [exact Hu|]. split; [exact Lu|]. split; [exact HE|].
  pose proof (e17_ddj_iter hb u g l (N.of_nat n1) rr Hu HE Hn1 Hg) as R2.
  rewrite Nat2N.id in R2. replace (length u + 6)%nat with (2 * p + 4)%nat in R2 by lia. exact R2.
Qed.
Lemma n1_big p k0 (n n1 : nat) (cw cz G : N) : (2 <= k0)%nat -> (k0 + 1 <= p)%nat ->
  4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 -> cz <= 3 * N.of_nat (2 * p + 1) ->
  N.of_nat n1 + cz = N.of_nat n + cw + absQ G (dtsN p) -> 62 <= N.of_nat n1.
Proof.
  intros Hk0 Hp Hsz B Q. rewrite (absQ_G p G ltac:(lia)) in Q. pose proof (qK_ge (p - 1)) as B2.
  assert (Hle : (k0 <= p - 1)%nat) by lia. pose proof (p4_le k0 (p - 1)%nat Hle) as B3. lia.
Qed.
Section AEnd.
Variables (p k0 jw : nat) (x : N).
Hypothesis Hk0 : (2 <= k0)%nat.
Hypothesis Hkj : (k0 <= jw)%nat.
Hypothesis Hp : (2 * k0 + jw <= p)%nat.
Hypothesis Hsz : 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0.
Hypothesis Hx4 : x mod 4 = 0.
Hypothesis Hxlt : x < 2 * p4 (S p).
Hypothesis Hdj : (x / p4 jw) mod 4 <> 3.
Theorem e22_aend hb w G (n : nat) g l rr : okW (lowW x jw) ->
  okG w -> length w = S p -> 1 <= idx w -> 6 <= G -> 4100 <= g ->
  (Ev w - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z -> AEndOut p hb w G n g l rr.
Proof.
  intros Hwj Hw Lw H1 HG Hg ET.
  destruct (cl_main p k0 jw x ltac:(clear - Hk0;lia) Hkj Hp Hsz Hx4 Hdj Hwj Hxlt) as [HC (u0 & Hu0 & EZ)].
  pose proof (abs_CL p (S p) _ w G ltac:(clear - HG Hdj Hk0 Hkj Hp;lia) ltac:(clear - HG Hdj Hk0 Hkj Hp;lia) HG ET HC) as HA. rewrite EZ in HA.
  destruct (abs_run _ _ _ _ _ _ HA hb l n (Dd *> [S0]^^(N.to_nat g) *> rr) Hw Lw ltac:(clear - HG Hdj Hk0 Hkj Hp;lia) H1)
    as (KZ & LZ & IZ & EvZ & n1 & Q & R).
  rewrite dtsN_length in LZ.
  assert (Hn1 : 62 <= N.of_nat n1).
  { apply (n1_big p k0 n n1 _ _ G Hk0 ltac:((clear - HG Hdj Hk0 Hkj Hp; lia)) Hsz) with (2 := Q).
    pose proof (cellsW_le3 ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB])) as B. rewrite LZ in B.
    assert (N.of_nat (S p + p) = N.of_nat (2 * p + 1)) by (clear;lia). clear - B;lia. }
  destruct (tail_run p k0 hb u0 n1 g l rr Hk0 Hsz Hu0 LZ Hn1 Hg) as (Hu & Lu & HE & R2).
  exists (u0 ++ repCA (k0 - 1)), (N.of_nat n1 + 9).
  split; [exact Hu|]. split; [exact Lu|]. split; [exact HE|]. split; [exact EvZ|]. split.
  - pose proof (cells_wE hb _ Hu) as EC. (clear - EC HG Hdj Hk0 Hkj Hp Q; lia).
  - eapply evstep_progress_trans; [exact R|]. exact R2.
Qed.
Theorem e22_aend0 hb w G (n : nat) g l rr w1 l0 sl0 : okW (lowW (4 * x) (jw + 1)) ->
  lowW x jw = w1 ++ [pB; pA] -> okGS (w1 ++ [pA; pDp]) = Some (l0, sl0) -> N.of_nat (S p) <= sl0 ->
  okG w -> length w = S p -> 1 <= idx w -> 6 <= G -> 4100 <= g ->
  (Ev w - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z -> AEndOut p hb w G n g l rr.
Proof.
  intros Hwj EW EK Hsl Hw Lw H1 HG Hg ET.
  set (T0 := x + 2 * p4 (S p)) in *.
  destruct (lowW_hi (S p - jw) jw T0) as [U EU]. replace (S p - jw + jw)%nat with (S p) in EU by (clear - HG Hdj Hk0 Hp;lia).
  assert (EL : lowW T0 jw = lowW x jw).
  { rewrite lin3r20_jumpc.lowW_mod, (lin3r20_jumpc.lowW_mod x). f_equal. unfold T0.
    assert (E : 2 * p4 (S p) = 2 * p4 (S p - S jw) * p4 (S jw)).
    { rewrite <- N.mul_assoc, <- p4_add. f_equal. f_equal. f_equal. clear - HG Hdj Hk0 Hp;lia. }
    rewrite E. apply N.Div0.mod_add. }
  rewrite EL, EW in EU.
  assert (HNW : NF (U ++ w1 ++ [pB; pA])) by (rewrite <- EU; apply NF_lowW).
  assert (HU : NF U) by (apply NF_app in HNW; tauto).
  assert (Hw1 : NF w1) by (apply NF_app in HNW as [_ H]; apply NF_app in H; tauto).
  set (u1 := U ++ w1).
  assert (Hu1 : NF u1) by (apply NF_app; split; assumption).
  assert (LU : length (U ++ w1 ++ [pB; pA]) = S p) by (rewrite <- EU; apply lowW_length).
  assert (T4 : T0 mod 4 = 0).
  { unfold T0. rewrite (pow4_S p). replace (x + 2 * (4 * p4 p)) with (x + 2 * p4 p * 4) by (clear;lia).
    rewrite N.Div0.mod_add. exact Hx4. }
  assert (Tlt : T0 < p4 (S (S p))) by (unfold T0; rewrite (pow4_S (S p)); (clear - Hxlt;lia)).
  assert (ETv : Tv (U ++ w1 ++ [pB; pA]) = T0).
  { rewrite <- EU. pose proof (Tv_lowW T0 (S p)) as E. rewrite T4, (N.mod_small _ _ Tlt) in E. (clear - E HG Hdj T0; lia). }
  assert (HokX : okG (u1 ++ [pA; pDp])).
  { unfold u1. rewrite <- app_assoc. apply (okGS_ext_okG U _ l0 sl0 HU EK).
    rewrite !length_app in LU. cbn [length] in LU. (clear - HG Hdj Hsl LU T0; lia). }
  assert (LX : length (u1 ++ [pA; pDp]) = S p).
  { unfold u1. rewrite !length_app in *. cbn [length] in *. (clear - HG Hdj LU T0; lia). }
  assert (EvX : Ev (u1 ++ [pA; pDp]) = (Ev w - Z.of_N (G - 2))%Z).
  { rewrite ET, (Ev_app u1 _ Hu1), <- ETv. replace (U ++ w1 ++ [pB; pA]) with (u1 ++ [pB; pA])
      by (unfold u1; rewrite <- app_assoc; reflexivity).
    rewrite Tv_app, N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity. }
  destruct p as [|p']; [(clear - HG Hdj Hk0 Hkj Hp Hx4 T0 T4; lia)|].
  assert (HL5 : 5 <= LpN p') by (destruct p' as [|q]; [(clear - HG Hdj Hk0 Hkj Hp Hx4 T0 T4; lia)|]; rewrite LpN_S; pose proof (LpN_pos q); (clear - H HG Hdj T0; lia)).
  destruct (mark_ad (S (S p')) hb w u1 G (N.to_nat (6 * LpN p')) l n
              (trainR (map N.to_nat (dtsN p')) (Dd *> [S0]^^(N.to_nat g) *> rr))
              Hw Lw ltac:((clear; lia)) H1 HG ltac:((clear - HG HL5 Hdj T0; lia)) Hu1 HokX LX EvX) as (n1 & Q1 & R1).
  destruct (okG_ad u1 Hu1 HokX) as [KZ1 LZ1]. rewrite LX in LZ1.
  pose proof (Ev_ad u1 Hu1) as EZ1. rewrite EvX in EZ1.
  assert (IZ1 : 1 <= idx (u1 ++ [pB; pB; pB])).
  { pose proof (idx_app_ge u1 [pB; pB; pB] Hu1) as Hi. assert (E : idx [pB; pB; pB] = 60) by reflexivity. (clear - E HG Hdj Hi T0 u1; lia). }
  destruct (cl_main1 (S p') k0 jw x ltac:((clear - Hk0; lia)) Hkj Hp Hsz Hx4 Hdj Hwj Hxlt) as (Hge & HC & u0 & Hu0 & EZ).
  cbv zeta in HC, EZ. replace (S p' - 1)%nat with p' in HC, EZ by (clear - HG Hdj Hk0 Hkj Hp T0; lia). fold T0 in Hge, HC, EZ.
  pose proof (six_LpN p') as E6.
  assert (ET1 : (Ev (u1 ++ [pB; pB; pB]) - Z.of_N (6 * LpN p' - 4 - 2) = Z.of_N (4 * T0 - 2 * p4 (S p')))%Z).
  { rewrite EZ1, ET. (clear - E6 HL5 Hge T0; lia). }
  pose proof (abs_CL p' (S (S (S p'))) _ (u1 ++ [pB; pB; pB]) (6 * LpN p' - 4) ltac:((clear - Hk0 Hp T0; lia)) ltac:((clear; (clear; lia))) ltac:((clear - HL5 T0; lia)) ET1 HC)
    as HA. rewrite EZ in HA.
  destruct (abs_run _ _ _ _ _ _ HA hb l n1 (Dd *> [S0]^^(N.to_nat g) *> rr) KZ1 LZ1 ltac:((clear; lia)) IZ1)
    as (KZ & LZ & IZ & EvZ & n2 & Q2 & R2).
  rewrite dtsN_length in LZ. replace (S (S (S p')) + p')%nat with (S (S p') + S p')%nat in LZ by (clear; lia).
  assert (EQ : N.of_nat n2 + cellsW ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB]) =
               N.of_nat n + cellsW w + absQ G (dtsN (S p'))).
  { cbn [dtsN absQ]. rewrite lin3e0_fastphi.LpF_eq. (clear - Q1 Q2 T0 u1; lia). }
  assert (Hn2 : 62 <= N.of_nat n2).
  { apply (n1_big (S p') k0 n n2 _ _ G Hk0 ltac:((clear - E6 ET ET1 EZ1 HG HL5 Hdj Hk0 Hkj Hp T0 u1; lia)) Hsz) with (2 := EQ).
    pose proof (cellsW_le3 ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB])) as B. rewrite LZ in B.
    assert (N.of_nat (S (S p') + S p') = N.of_nat (2 * S p' + 1)) by (clear; lia). (clear - B; lia). }
  destruct (tail_run (S p') k0 hb u0 n2 g l rr Hk0 Hsz Hu0 LZ Hn2 Hg) as (Hu & Lu & HE & R3).
  unfold AEndOut. exists (u0 ++ repCA (k0 - 1)), (N.of_nat n2 + 9).
  split; [exact Hu|]. split; [exact Lu|]. split; [exact HE|]. split.
  - rewrite EvZ, EZ1. cbn [dtsN absT]. rewrite lin3e0_fastphi.LpF_eq. reflexivity.
  - split.
    + pose proof (cells_wE hb _ Hu) as EC. (clear - EC EQ T0; lia).
    + cbn [dtsN map trainR]. rewrite lin3e0_fastphi.LpF_eq. eapply progress_trans; [exact R1|].
      replace (N.to_nat (6 * LpN p') - 4)%nat with (N.to_nat (6 * LpN p' - 4)) by (clear; lia).
      eapply evstep_progress_trans; [exact R2|]. exact R3.
Qed.
End AEnd.
Theorem psiE_life PE rho : rho < LpN PE ->
  Z.of_N (usedFN (FE PE tE) rho rho) = (Ev (blkN PE rho) + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z.
Proof.
  intro Hr. pose proof (LpN_pos PE) as HL.
  assert (HF : famOK (FE PE tE)) by (left; reflexivity).
  rewrite (used_psi (FE PE tE) rho rho HF ltac:(cbn [maxSN]; lia) ltac:(lia)), N.sub_diag.
  unfold psi. rewrite <- !nat_N_Z, !(cells_fam (FE PE tE)) by (try exact HF; cbn [maxSN]; lia).
  cbn [levF rrF isOdd hdF baseF]. unfold gB.
  pose proof (idx3 (blkN PE rho) ltac:(pose proof (valW_blkN PE rho Hr); lia)) as I3.
  rewrite (idx_blkN PE rho Hr), blkN_length in I3. lia.
Qed.
Theorem e22_value p hb w u G (n : nat) nE : (1 <= p)%nat -> okG w -> length w = S p -> NF u ->
  length u = (2 * p - 2)%nat -> okG (wEof hb u) ->
  Ev (u ++ [pB; pDp; pB]) = absT (Ev w) G (dtsN p) ->
  nE + cellsW (wEof hb u) = N.of_nat n + cellsW w + absQ G (dtsN p) + 7 + N.of_nat (hdd hb) ->
  let T0 := (Ev w - Z.of_N (G - 2))%Z in
  let h := Z.of_nat (hdd hb) in
  (15 * Ev (wEof hb u) = 256 * (30 * (h + 1) + 1) * 16 ^ Z.of_nat p - 480 * 4 ^ Z.of_nat p * T0 - 76)%Z /\
  (5 + 3 * Z.of_N (idx (wEof hb u)) + Z.of_N nE =
   Ev (wEof hb u) + Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G + Z.of_N (qK (p - 1)) + h + 4 * Z.of_nat p + 24)%Z /\
  idx (wEof hb u) < LpN (2 * p + 4) /\
  Z.of_N (usedFN (FE (2 * p + 4) tE) (idx (wEof hb u)) (idx (wEof hb u))) =
    (Ev (wEof hb u) + 2 * Z.of_nat (2 * p + 4) + Z.of_N (gB (2 * p + 4) 0))%Z.
Proof.
  intros Hp Hw Lw Hu Lu HE EZ EQ T0 h.
  pose proof (Ev_wE hb u Hu) as EE. rewrite EZ in EE.
  pose proof (absT_closed p (Ev w) G Hp) as EA. fold T0 in EA.
  pose proof (idx3 _ (okG_fex _ HE)) as I3. rewrite wE_length, Lu in I3.
  destruct (okG_blk _ HE) as (_ & Hlt & Hb). rewrite wE_length, Lu in Hlt, Hb.
  replace (2 * p - 2 + 6)%nat with (2 * p + 4)%nat in * by lia.
  assert (V1 : (15 * Ev (wEof hb u) = 256 * (30 * (h + 1) + 1) * 16 ^ Z.of_nat p - 480 * 4 ^ Z.of_nat p * T0 - 76)%Z).
  { rewrite Lu in EE. replace (S (2 * p - 2)) with (2 * p - 1)%nat in EE by lia.
    assert (E2 : (4 * 4 ^ Z.of_nat (2 * p - 1) = 16 ^ Z.of_nat p)%Z).
    { rewrite <- Z.pow_succ_r by lia. replace (Z.succ (Z.of_nat (2 * p - 1))) with (2 * Z.of_nat p)%Z by lia.
      rewrite Z.pow_mul_r by lia. reflexivity. }
    fold h in EE. clearbody T0 h. clear -EE EA E2.
    set (a := (4 ^ Z.of_nat p)%Z) in *. set (b := (16 ^ Z.of_nat p)%Z) in *. set (c := (4 ^ Z.of_nat (2 * p - 1))%Z) in *.
    set (A := absT (Ev w) G (dtsN p)) in *. set (aT := (a * T0)%Z) in *.
    replace (15 * a * T0)%Z with (15 * aT)%Z in EA by (unfold aT; ring).
    replace (480 * a * T0)%Z with (480 * aT)%Z by (unfold aT; ring).
    clearbody a b c A aT. nia. }
  split; [exact V1|]. split.
  - rewrite (absQ_G p G Hp) in EQ. fold h. lia.
  - split; [exact Hlt|]. rewrite (psiE_life _ _ Hlt), Hb. reflexivity.
Qed.
Theorem e22_ovf_of p x hb w G (n : nat) g l K rr : (1 <= p)%nat ->
  okG w -> length w = S p -> AEndOut p hb w G n g (ls l K) rr ->
  (Ev w - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z ->
  let PE := (2 * p + 4)%nat in
  let h := Z.of_nat (hdd hb) in
  let EvE := ((256 * (30 * (h + 1) + 1) * 16 ^ Z.of_nat p - 480 * 4 ^ Z.of_nat p * Z.of_N (x + 2 * p4 (S p)) - 76) / 15)%Z in
  let a := (EvE + Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G + Z.of_N (qK (p - 1)) + h + 4 * Z.of_nat p + 24)%Z in
  let life := (EvE + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z in
  (life + Z.of_nat (cOv PE) + 4 <= Z.of_N g)%Z ->
  exists rho nE,
    (5 + 3 * Z.of_nat rho + Z.of_nat nE = a)%Z /\
    cfgR (ls l K) n (reg hb w)
         (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN p)) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + nE))))
         (WOv PE *> [S0]^^(Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (cOv PE))) *> rr).
Proof.
  intros Hp Hw Lw (u & nE & Hu & Lu & HE & EZ & EQ & R) ET PE h EvE a life Hroom.
  destruct (e22_value p hb w u G n nE Hp Hw Lw Hu Lu HE EZ EQ) as (V1 & V2 & Hlt & V3).
  rewrite ET in V1. fold h in V1, V2. fold PE in Hlt, V3, R.
  assert (EE : Ev (wEof hb u) = EvE).
  { unfold EvE. apply Z.div_unique_exact; [lia|]. rewrite <- V1. reflexivity. }
  rewrite EE in V2, V3.
  set (rho := idx (wEof hb u)) in *.
  exists (N.to_nat rho), (N.to_nat nE).
  split; [unfold a; lia|].
  eapply progress_trans; [exact R|].
  pose proof (phiFN_eq (FE PE tE) (N.to_nat rho)) as EP. rewrite N2Nat.id in EP. rewrite EP. cbn [phiF fst].
  pose proof (usedFN_eq (FE PE tE) (N.to_nat rho) (N.to_nat rho)) as EU. rewrite N2Nat.id in EU.
  assert (Hr' : (N.to_nat rho < Lp PE)%nat) by (rewrite LpN_eq in Hlt; lia).
  pose proof (bc_ovf_x PE (N.to_nat rho) l K (N.to_nat nE)
                (Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (cOv PE))) rr Hr') as R2.
  replace (usedF (FE PE tE) (N.to_nat rho) (N.to_nat rho) + cOv PE + Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (cOv PE)))%nat
    with (N.to_nat (g - 4)) in R2 by (unfold life in *; (clear - EU EvE Hp Hroom PE V3 rho;lia)).
  exact R2.
Qed.
End lin3e22_aend.
