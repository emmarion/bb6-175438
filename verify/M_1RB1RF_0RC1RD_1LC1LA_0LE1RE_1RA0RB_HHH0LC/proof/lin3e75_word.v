From L3 Require Import c4_to_r14_win e21_to_e196_balance e9_to_e16_pi e15_to_e17_bval e22_aend_to_aend e22_to_e57_ev e28_to_e28_merge e63_to_e72_lev e72_climb_to_climb.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3s7_blk lin3e19_can.
Import lin3k_phi lin3s7_blk lin3e15_cross lin3e22_climb lin3e22_fam lin3e22_stop lin3e69_stop lin3e72_word.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation pA := lin3k_phi.pA.
Local Notation X k i := (xs (x0Kap k) (DKap k) i).
Import lin3e19_can lin3e36_res lin3e78_old.
Definition Base (p k0 jw : nat) : Prop :=
  (2 <= k0)%nat /\ (k0 <= jw)%nat /\ (2 * k0 + jw <= p)%nat /\ 4 * N.of_nat (2 * p + 1) + 7 <= 4 ^ N.of_nat k0.
Lemma counter_four k i : (1 <= i)%nat -> X k i mod 4 = 0.
Proof.
  destruct i as [|i]; [lia|]. intro I. cbn [xs]. unfold DKap.
  replace (16 * xs (x0Kap k) (80*p4 k -8) i - (80*p4 k-8)) with
    ((4*xs (x0Kap k) (80*p4 k-8) i-(20*p4 k-2))*4) by lia.
  apply N.Div0.mod_mul.
Qed.
(* For each positive counter index the lower digits have the
   same guard test as the early registers, with constants 348 and 8. *)
Lemma counter_ok k i j : (3 <= k)%nat -> (1 <= i)%nat -> (j <= 2*k+6)%nat ->
  okW (lowW (X k i) j).
Proof.
  intros K I J. apply clear_ok; [apply lin3r20_jumpc.NF_lowW|].
  pose proof (lin3r20_jumpc.Tv_lowW (X k i) j) as E.
  rewrite (counter_four k i I), N.add_0_r in E. rewrite E, lowW_length.
  pose proof (xs_closed k i) as T. fold (p16 i) in T. clear E.
  set (x := X k i) in *. clearbody x.
  intros l d L D H. set (m := Nat.min (S l) (S (S k))).
  assert (M : (2 <= m <= S l)%nat) by (clear - K L; unfold m; lia).
  assert (B : d <= N.of_nat (guardLimit Counter m)).
  { clear - K L J D. unfold guardLimit, guardCutoff. destruct (Nat.ltb m 5) eqn:F.
    - apply Nat.ltb_lt in F. unfold m in *. lia.
    - unfold m. lia. }
  assert (Q : (x + d) mod p4 m = 0).
  { rewrite <- (mod_low _ m (S j)) by (clear - M L; lia). rewrite <- N.Div0.add_mod_idemp_l.
    rewrite mod_low by (clear - M L; lia). rewrite <- (mod_low _ m (S l)) by exact (proj2 M). rewrite H. apply N.Div0.mod_0_l. }
  apply N.Lcm0.mod_divide in Q as [a A].
  destruct (p4_div m (S (S k)) (Nat.le_min_r _ _)) as [f F]. rewrite !pow4_S in F.
  assert (Z : exists e, p16 i=2*e).
  { destruct i as [|i]; [lia|]. exists (8*p16 i). rewrite p16_S. lia. }
  destruct Z as [e U]. unfold cKap, DKap in T.
  apply (guard_gap Counter i m d (fun _ => I) (proj1 M) (conj (proj1 D) B)).
  apply (mod_balance _ _ _ ((5+15*e)*f) (15*a)).
  replace ((5+15*e)*f*p4 m) with ((5+15*e)*(f*p4 m)) by ring. rewrite <- F, U in *.
  pose proof (p4_pos k) as P. clear - T A P. nia.
Qed.

Lemma top_space_block x w q : 1 <= w -> q*4*w <= x < q*4*w + 3*w -> (x / w) mod 4 <> 3.
Proof.
  intros W B. replace x with ((x-q*4*w)+q*4*w) by lia.
  rewrite N.div_add by lia. rewrite N.Div0.mod_add.
  assert ((x-q*4*w)/w < 3) by (apply N.div_lt_upper_bound; lia).
  rewrite N.mod_small by lia. lia.
Qed.
(* If 4^(k+2i) reaches the window, 8*4^k*16^i is a whole
   number of windows. The remainder crosses zero, one or 23 more
   windows according to the position of 2i relative to j. *)
Lemma counter_top k i j : (3 <= k)%nat -> (k+2 <= j)%nat ->
  (2*i < j \/ 2*i = S j)%nat -> (X k i / p4 j) mod 4 <> 3.
Proof.
  intros K J E. pose proof (xs_closed k i) as T.
  set (x := X k i) in *. clearbody x. unfold cKap, DKap in T.
  assert (U : 16*p4 k <= p4 j) by (change 16 with (p4 2); rewrite <- p4_add; apply N.pow_le_mono_r; lia).
  assert (V : 64 <= p4 k) by (change 64 with (p4 3); apply N.pow_le_mono_r; lia).
  rewrite N.mul_add_distr_r, <- N.mul_assoc, p16_p4 in T.
  destruct (lt_dec (k+2*i) j) as [C|C].
  - rewrite <- p4_add in T.
    assert (4*p4 (k+2*i)<=p4 j) by (rewrite <- pow4_S; apply N.pow_le_mono_r; lia).
    assert (256*p4 (2*i)<=p4 j) by (change 256 with (p4 4); rewrite <- p4_add; apply N.pow_le_mono_r; lia).
    apply (top_space_block _ _ 0); lia.
  - destruct (p4_div j (k+2*i) ltac:(lia)) as [q A]. rewrite p4_add in A. rewrite A in T.
    destruct (le_lt_dec (2*i+2) j) as [L|L].
    + assert (16*p4 (2*i)<=p4 j) by (change 16 with (p4 2); rewrite <- p4_add; apply N.pow_le_mono_r; lia).
      apply (top_space_block _ _ (2*q)); [lia|].
      replace (2*q*4*p4 j) with (8*(q*p4 j)) by ring. lia.
    + assert (R : (j = S (2*i) \/ 2*i = S j)%nat) by lia. destruct R as [R|R].
      * assert (p4 j=4*p4 (2*i)) by (rewrite R, pow4_S; reflexivity).
        apply (top_space_block _ _ (2*q+1)); [lia|].
        replace ((2*q+1)*4*p4 j) with (8*(q*p4 j)+4*p4 j) by ring. lia.
      * rewrite R, pow4_S in T. apply (top_space_block _ _ (2*q+23)); [lia|].
        replace ((2*q+23)*4*p4 j) with (8*(q*p4 j)+92*p4 j) by ring. lia.
Qed.
Lemma win_counter p k0 j k i : Base p k0 j -> (3 <= k)%nat -> (k+2 <= j <= 2*k+6)%nat ->
  (2*i < j \/ 2*i = S j)%nat -> (1 <= i)%nat -> winA p k0 j (X k i) = true.
Proof.
  intros (B1 & B2 & B3 & B4) K J E I. unfold winA, winBase.
  rewrite (proj2 (Nat.leb_le _ _) B1), (proj2 (Nat.leb_le _ _) B2), (proj2 (Nat.leb_le _ _) B3), (proj2 (N.leb_le _ _) B4).
  rewrite (counter_four k i ltac:(lia)), (proj2 (N.eqb_neq _ _) (counter_top k i j K (proj1 J) E)).
  exact (okW_okb _ (counter_ok k i j K ltac:(lia) ltac:(lia))).
Qed.
Lemma X0 k : (3 <= k)%nat -> x0Kap k = Tv ([pA] ++ repeat pC (k - 2) ++ [pB; pA]).
Proof.
  intro K. pose proof (x0Kap_15 k) as E. unfold cKap, DKap in E.
  pose proof (Tv_rep pC (k-2) [pB;pA]) as C.
  rewrite Tv_app, length_app, repeat_length. cbn [length tdg] in C |- *.
  replace (k-2+2)%nat with k in * by lia.
  rewrite (pow4_S k) in C. change (p4 3) with 64 in C. change (Tv [pB;pA]) with 44 in C.
  change (Tv [pA]) with 12. pose proof (p4_pos k). lia.
Qed.
Definition w1of (c k : nat) : list ps := repeat pD c ++ [pA] ++ repeat pC (k - 2).
Lemma w1of_len c k : (2 <= k)%nat -> length (w1of c k) = (c + k - 1)%nat.
Proof. intro H. unfold w1of. rewrite !length_app, !repeat_length. cbn [length]. lia. Qed.
Lemma w1of_gdb c k t : (3 <= k)%nat -> gdb t = true -> gdb (w1of c k ++ t) = true.
Proof.
  intros K G. unfold w1of. rewrite <- !app_assoc. apply gdb_repeat; [tauto|].
  replace (k - 2)%nat with (S (k - 3)) by lia. cbn [repeat app gdb].
  rewrite gdb_repeat by tauto. reflexivity.
Qed.
Lemma okGS_x0 c k : (3 <= k)%nat ->
  exists l sl, okGS ((pD :: w1of c k) ++ [pA; pDp]) = Some (l, sl) /\ 3 * 4 ^ N.of_nat (S k) <= sl.
Proof.
  intro K. pose proof (w1of_gdb c k [] K eq_refl) as W. rewrite app_nil_r in W.
  destruct (gdb_prefix _ [pA; pDp] 21 3 W eq_refl) as (l & s & E & _).
  eexists _, _. split; [exact (okGS_D _ _ _ E)|].
  rewrite (okGS_len _ _ _ E), length_app, w1of_len by lia.
  pose proof (lin3e28_cert.p4_le_Lp (c + k - 1 + length [pA; pDp])).
  assert (4 ^ N.of_nat (S k) <= 4 ^ N.of_nat (c + k - 1 + length [pA; pDp]))
    by (apply N.pow_le_mono_r; cbn [length]; lia).
  lia.
Qed.
Lemma win0_tail w1 p :
  match rev (w1 ++ [pB; pA]) with
  | pA :: pB :: rw1 =>
      match lin3s7_blk.okGS (rev rw1 ++ [pA; pDp]) with Some (_, sl) => N.of_nat (S p) <=? sl | None => false end
  | _ => false
  end = match lin3s7_blk.okGS (w1 ++ [pA; pDp]) with Some (_, sl) => N.of_nat (S p) <=? sl | None => false end.
Proof. rewrite rev_app_distr. cbn [rev app]. rewrite rev_involutive. reflexivity. Qed.
Lemma win0_ok p k0 jw k c : Base p k0 jw -> (3 <= k)%nat -> jw = (S c + S k)%nat ->
  N.of_nat (S p) <= 3 * 4 ^ N.of_nat (S k) -> win0 p k0 jw (x0Kap k) = true.
Proof.
  intros (B1 & B2 & B3 & B4) Hk -> Hp.
  remember (w1of c k) as w1 eqn:Ew.
  assert (EX : x0Kap k = Tv (pD :: w1 ++ [pB; pA])).
  { rewrite (X0 k Hk). subst w1. unfold w1of. rewrite <- !app_assoc. symmetry. exact (Tv_runD (S c) _). }
  assert (G : gdb ((pD :: w1 ++ [pB; pA]) ++ [pD]) = true).
  { cbn [app]. rewrite <- app_assoc. subst w1. apply gdb_cons; [tauto|]. exact (w1of_gdb c k [pB;pA;pD] Hk eq_refl). }
  destruct (gdb_ok _ G) as (HN & _ & Hb). pose proof (proj1 (proj1 (NF_app _ _) HN)) as HNV.
  assert (LV : length (pD :: w1 ++ [pB; pA]) = (S c + S k)%nat).
  { cbn [length]. rewrite length_app. subst w1. rewrite w1of_len by lia. cbn [length]. lia. }
  assert (E1 : lowW (Tv (pD :: w1 ++ [pB; pA])) (S c + S k) = pD :: w1 ++ [pB; pA]).
  { rewrite <- LV. apply lowW_Tv. exact HNV. }
  assert (E2 : (Tv (pD :: w1 ++ [pB; pA]) / 4 ^ N.of_nat (S c + S k)) mod 4 = 0).
  { pose proof (Tv_digit [] pD (w1 ++ [pB; pA])) as D. cbn [app tdg] in D.
    replace (S (length (w1 ++ [pB; pA]))) with (S c + S k)%nat in D by (cbn [length] in LV; lia). exact D. }
  assert (E3 : lowW (4 * Tv (pD :: w1 ++ [pB; pA])) (S c + S k + 1) = (pD :: w1 ++ [pB; pA]) ++ [pD]).
  { replace (4 * Tv (pD :: w1 ++ [pB; pA])) with (Tv ((pD :: w1 ++ [pB; pA]) ++ [pD]))
      by (rewrite Tv_app; change (Tv [pD]) with 0; change (4 ^ N.of_nat (length [pD])) with 4; lia).
    replace (S c + S k + 1)%nat with (length ((pD :: w1 ++ [pB; pA]) ++ [pD])) by (rewrite length_app, LV; cbn [length]; lia).
    apply lowW_Tv. exact HN. }
  unfold win0, winBase. rewrite EX, E3, Hb, E1, E2, Tv_mod4.
  rewrite (proj2 (Nat.leb_le _ _) B1), (proj2 (Nat.leb_le _ _) B2), (proj2 (Nat.leb_le _ _) B3), (proj2 (N.leb_le _ _) B4).
  change (pD :: w1 ++ [pB; pA]) with ((pD :: w1) ++ [pB; pA]). rewrite (win0_tail (pD :: w1) p).
  subst w1. destruct (okGS_x0 c k Hk) as (l & sl & E & Hs). rewrite E.
  cbn [N.eqb negb andb]. apply N.leb_le. lia.
Qed.
(* One odd-width window works at every positive visit. *)
Lemma positive_visit p k0 j k i : Base p k0 j -> (3 <= k)%nat -> (k+2 <= j <= 2*k+6)%nat ->
  Nat.odd j = true -> (1 <= i)%nat -> winA p k0 j (X k i) = true.
Proof.
  intros B K J O H. apply Nat.odd_spec in O as [h A]. destruct (le_lt_dec i (S h)) as [I|I].
  - exact (win_counter p k0 j k i B K J ltac:(lia) H).
  - replace i with (S h+(i-S h))%nat by lia.
    rewrite (winA_orbit _ _ (DKap_le k)) by lia. exact (win_counter p k0 j k (S h) B K J ltac:(lia) ltac:(lia)).
Qed.
Lemma shifted_window p k0 j x :
  winA p k0 j x = true -> lin3r14_win.winOK (4*x) (S j) = true.
Proof.
  unfold winA. intro W. apply andb_prop in W as [B O].
  destruct (winBase_ok p k0 j x B) as (_ & _ & _ & _ & D & T).
  unfold lin3r14_win.winOK. apply andb_true_intro. split.
  - rewrite pow4_S, N.Div0.div_mul_cancel_l by lia. apply negb_true_iff, N.eqb_neq. exact T.
  - change 4 with (p4 1). replace (S j) with (j+1)%nat by lia. rewrite lowW_shift by exact D.
    exact (okW_okb _ (okW_snocD _ _ (lin3r20_jumpc.NF_lowW _ _) (okb_ok _ O))).
Qed.
Theorem wins p k0 j k j0 : Base p k0 j -> (3 <= k)%nat -> (k+2 <= j <= 2*k+6)%nat ->
  Nat.odd j = true -> (S j <= 2*j0)%nat -> N.of_nat (S p) <= 3*p4 (S k) -> winsB p k0 j k j0 = true.
Proof.
  intros B K J O E P. unfold winsB.
  rewrite (win0_ok p k0 j k (j-k-2) B K ltac:(lia) P).
  rewrite (proj2 (Nat.leb_le _ _) E), andb_true_r. cbn [andb].
  apply forallb_forall. intros i H. apply in_seq in H.
  apply (positive_visit p k0 j k i B K J O). lia.
Qed.
