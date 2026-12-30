(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e12_to_e12_place
 e15_to_e17_bval e22_to_e57_ev e21_to_e196_balance e25_to_e67_next e35_to_e702_origin e56_to_e71_step e63_to_e72_lev e68_to_e70_alg e68_to_e71_cert e70_to_e84_gen e72_climb_to_climb e72_to_e76_num
 e74_to_e76_ev e74_to_e91_irr r_to_t_count.
From L3 Require lin3e23_val2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e84_even.
Local Open Scope Z_scope.
Import lin3d16_seeds lin3e16_child lin3e23_seq lin3e65_const lin3e69_lci lin3e69_easy lin3e69_seq lin3e55_off lin3e56_memo lin3e63_step lin3e67_step
 lin3e67_lock lin3e70_chk lin3e70_step lin3e71_step lin3e72_lev lin3e72_run lin3e67_next lin3e72_num lin3e72_climb lin3d26_debris
 lin3e76_num.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation F := (FF (2 * lp l + 4)).
Theorem pref_short t : F <= t ->
  evT p c k gA gB (Z.to_N t) /\ roomE p c k gA gB (Z.to_N t).
Proof.
  intro Ht. destruct (factsE m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & E1 & Q0 & Q1 & FQ & LQ).
  pose proof (EV_bds m0 l Hm He HN HL) as (_ & _ & _ & EVhi).
  pose proof (atoms m0 l Hm He HN HL) as (_ & Qeq & _).
  destruct (aE_val m0 l Hm He HN HL) as (_ & ELf & ECo & EDb).
  destruct (statsE m0 p Hm (lev_p m0 l ltac:(lia) HN HL)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A10 & _).
  assert (EH : Z.of_N (Z.to_N t - 2) = t - 2) by lia.
  assert (H0 : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N (Z.to_N t - 2)).
  { rewrite EH. lia. }
  pose proof (FbT_val m0 l Hm He HN HL _ H0) as EFb. rewrite EH in EFb.
  assert (H41 : (4100 <= FbT p c k gA gB (Z.to_N t - 2))%N) by lia.
  assert (EU : lin3e16_chk.U16c (2 * p + 4) 4 = 8 * LN_ (2 * p + 4) - 6 * Z.of_nat p - 12).
  { rewrite U16c_k by lia. rewrite A10. lia. }
  split.
  - unfold evT. repeat split.
    + lia.
    + exact (bevE m0 l Hm He HN HL _ H0).
    + unfold ovfB. apply Z.leb_le. rewrite ELf, ECo, EFb. lia.
    + exact (offAllE m0 l Hm He HN HL _ H41).
  - unfold roomE, gsE, gF. rewrite ELf, ECo, EFb, EDb, EU. change (Z.of_nat 4) with 4.
    set (L2 := LN_ (2 * p + 4)) in *. clearbody L2.
    split; lia.
Qed.
End Real.
Section Even.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (kOf l).
Local Notation F := (FF (2 * lp l + 4)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation K1 := (K1Z (lp l) (lc l) (kOf l) (lgA l) (lgB l) ++ map N.to_nat (lTkA l)).
Lemma evC_real : evC p c kk gA gB (lNA l) 0.
Proof. destruct HR as (_ & HN & HL & HNA). exact (evC_all m0 l Hm He HN HL HNA). Qed.
Lemma even_shape : map N.to_nat (evenTail l) = K1.
Proof.
  destruct evC_real as (_ & _ & _ & _ & _ & A & R & _).
  cbn [evenTail map]. rewrite (tail_shape m0 l HR A).
  replace (N.to_nat (reTokE l)) with (3 + Z.to_nat (mRE p c kk gA gB))%nat by (unfold reTokE; lia).
  reflexivity.
Qed.
Lemma even_ok : Forall (le 2%nat) (map N.to_nat (evenTail l)).
Proof.
  rewrite even_shape. unfold K1Z. apply Forall_app. split.
  - apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. apply dstk_ge2.
  - exact (proj1 (proj1 HR)).
Qed.
Theorem even_prefix (t : Z) : F <= t -> prefixAt (S m0) (evenTail l) (tAzE l) t.
Proof.
  unfold prefixAt. rewrite even_shape.
  intro Ht. pose proof HR as (HS & HN & HL & HNA). destruct HS as (HKA & HKB & MA & MB & _).
  destruct (pref_short m0 l Hm He HN HL t Ht) as [HT HRm].
  pose proof evC_real as HC0. pose proof (chC_all m0 l Hm He HN HL) as HCh.
  pose proof (lev_p m0 l ltac:(lia) HN HL) as Ep.
  assert (HF1 : 1 <= F) by (unfold FF; apply (Z.pow_le_mono_r 4 0); lia).
  intros G X HX.
  pose proof (table_offset m0 p _ Ep (YzL_all m0 l Hm He HN HL)) as Cost.
  destruct (pre_childE p c kk gA gB (lNA l) 0 KAc KBc HKA HKB MA (MB O) (Z.to_N t) (eAz (S m0)) G X HC0 HT HCh HRm HX Cost)
    as (sf & nf & gf & HsL & Eg & EN & Rn).
  apply paid_total in EN. fold (tAzE l) in EN.
  rewrite (Qn_pk m0 p Ep) in HsL, Eg, Rn.
  exists (N.to_nat sf), nf, gf. split; [exact HsL|]. split; [|split].
  - rewrite Z2N.id in Eg by lia. lia.
  - rewrite Z2N.id by lia. lia.
  - rewrite <- !app_assoc. exact Rn.
Qed.
End Even.
End lin3e84_even.

Module lin3e72_ind.
Import lin3d16_seeds lin3e16_child lin3e23_seq lin3e56_memo lin3e56_k3 lin3e67_step
 lin3e70_step lin3e71_step lin3e72_run lin3e84_even.
Local Open Scope Z_scope.
Definition tailAt n l := if Nat.even n then tailO l else evenTail l.
Definition timeAt n l := if Nat.even n then tAz l else tAzE l.
Fixpoint seqL (n : nat) : Lv :=
  match n with
  | O => lv3
  | S j => let l := seqL j in nextL (S (S j)) l (tailAt j l) (timeAt j l)
  end.
Lemma odd_S n : Nat.even n = true -> Nat.odd (S n) = true.
Proof. intro H. rewrite Nat.odd_succ. exact H. Qed.
Lemma n_ev n : Nat.odd n = true -> (2 <= S n)%nat /\ Nat.even (S n) = true.
Proof. intro H. split; [destruct n; [discriminate | lia]|]. rewrite Nat.even_succ. exact H. Qed.
Lemma even_S n : Nat.even n = false -> Nat.even (S n) = true /\ (2 <= S n)%nat.
Proof.
  intro H. destruct (n_ev n (proj2 (negb_true_iff _) H)) as [A B]. exact (conj B A).
Qed.
(* Only the prefix depends on parity. Its shorter lower bound is
   also used when a frozen root returns with less than a full gap. *)
Lemma prefixes n l : RealL (S n) l ->
  let F := FF (2 * lp l + 4) in
  Forall (le 2%nat) (map N.to_nat (tailAt n l)) /\ F * F + 6 <= timeAt n l /\
  forall x, (if Nat.even n then F * F + 6 else F) <= x ->
    prefixAt (S (S n)) (tailAt n l) (timeAt n l) x.
Proof.
  intro R. unfold tailAt, timeAt. destruct (Nat.even n) eqn:E.
  - pose proof R as (_ & HN & HL & _). pose proof (lin3e69_seq.kOf_aff (S n) l ltac:(lia) HN HL) as A.
    split; [exact (tail_ok _ _ R A)|]. exact (odd_long _ _ R A ltac:(lia) (odd_S n E)).
  - destruct (even_S n E) as [He Hm]. pose proof R as (_ & N & L & _).
    split; [exact (even_ok _ _ Hm He R)|]. split.
    + exact (tA_lbE _ _ Hm He N L).
    + exact (even_prefix _ _ Hm He R).
Qed.
End lin3e72_ind.

Module lin3e72_join.
Import lin3e16_child lin3e23_seq lin3e65_const lin3e67_step lin3e71_step lin3e72_ind.
Local Open Scope Z_scope.
Theorem memo_seq_closed n : RealL (S n) (seqL n).
Proof.
  induction n as [|n R]; [exact real3|].
  pose proof R as (_ & _ & (E & _) & _).
  destruct (prefixes n _ R) as (HK & T & Run).
  refine (next_real (S n) (seqL n) _ (timeAt n (seqL n)) E HK ltac:(nia) (Run _ _) (Run _ _)).
  - unfold shifted, eAz, eBz, aL. destruct (Nat.even n); nia.
  - destruct (Nat.even n); nia.
Qed.
End lin3e72_join.

Module lin3e74_run.
Import lin3e23_seq lin3e65_const lin3e65_lock lin3e69_lci lin3e69_seq lin3e56_memo lin3e56_k3 lin3e67_step lin3e70_step lin3e72_ind lin3e72_join
 lin3e74_cyc lin3e74_c0.
Local Open Scope Z_scope.
Lemma na0 : (lNA lv3 <=? WB (lp lv3) - 2) && (Z.of_N (lgSB lv3) <=? 16 ^ Z.of_nat (lp lv3)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma na_seq n : lNA (seqL n) <= WB (lp (seqL n)) - 2.
Proof.
  destruct n as [|n].
  - pose proof na0 as H. apply andb_prop in H as [H _]. apply Z.leb_le in H. exact H.
  - cbn [seqL nextL lNA lp]. lia.
Qed.
Lemma pw2_L q : lin3s2_train.pw2 q = 6 * LN_ q + 2.
Proof.
  unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. pose proof (lin3e17_law.LpN_Z q) as E. fold (LN_ q) in E.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in E by lia.
  replace (Z.of_nat (2 * q + 3)) with (2 * Z.of_nat q + 3) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (2 ^ 2) with 4. change (2 ^ 3) with 8. lia.
Qed.
Lemma gsb_seq n : Z.of_N (lgSB (seqL n)) <= 16 ^ Z.of_nat (lp (seqL n)).
Proof.
  destruct n as [|n].
  - pose proof na0 as H. apply andb_prop in H as [_ H]. apply Z.leb_le in H. exact H.
  - destruct (memo_seq_closed (S n)) as (_ & HN & HL & _).
    assert (E : Z.of_N (lgSB (seqL (S n))) = Z.of_N (Z.to_N (lin3s2_train.pw2 (S (lp (seqL (S n)))) + 1200 * aL (S (S n)) + 676))).
    { cbn [seqL nextL lgSB lp].
        replace (S (4 * lp (seqL n) + 10)) with (4 * lp (seqL n) + 11)%nat by lia; reflexivity. }
    rewrite E, pw2_L.
    pose proof (lev_L4 (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as L4.
    pose proof (P4_L (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as PL.
    pose proof (Q_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as QG.
    pose proof (lev_am (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as Am.
    pose proof (lev_a4 (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as A4.
    pose proof (lev_pa (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as Pa.
    assert (AP : 3 * aL (S (S n)) + 1 <= 4 ^ Z.of_nat (lp (seqL (S n)))) by (rewrite A4; apply Z.pow_le_mono_r; lia).
    pose proof (lin3e17_law.LpN_Z (S (lp (seqL (S n))))) as E2. fold (LN_ (S (lp (seqL (S n))))) in E2.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia.
    set (qq := 16 ^ Z.of_nat (lp (seqL (S n)))) in *. set (pp := 4 ^ Z.of_nat (lp (seqL (S n)))) in *.
    set (l1 := LN_ (S (lp (seqL (S n))))) in *. set (l0 := LN_ (lp (seqL (S n)))) in *. set (aa := aL (S (S n))) in *.
    set (p4s := 4 ^ Z.of_nat (S (lp (seqL (S n))))) in *. clearbody qq pp l1 l0 aa p4s. lia.
Qed.
Section Run.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation K := (KfL (lp (seqL n))).
Theorem G0_seq : lin3e23_end.G0Z p K (S n + 2) = 6 * LN_ p - 298 * aL (S n) - 122.
Proof. exact (G0_val (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n)). Qed.
End Run.
End lin3e74_run.

Module lin3e74_rec.
Import lin3e56_k3 lin3e63_step lin3e69_seq lin3e71_step lin3e72_ind lin3e72_join.
Local Open Scope nat_scope.
End lin3e74_rec.

Module lin3e79_room.
Import lin3t_round lin3k_phi lin3b1_jump lin3d18_frame lin3d25_comp lin3d27_death lin3e22_chk lin3e65_lock lin3e35_kap lin3e35_cst lin3e56_memo lin3e72_ind
 lin3e74_c0 lin3e23_end.
Local Open Scope Z_scope.
Lemma KdU_bnd q : (1 <= q)%nat -> lin3d27_death.Kd q + lin3d25_comp.Uout q + 4 <= 10 * Z.of_N (LpN q).
Proof.
  intro Hq. pose proof (U16_gen q Hq) as H.
  rewrite lin3e30_gen.U16_fast, lin3e16_chk.U16c_eq in H. lia.
Qed.
Definition roomNeed (n : nat) : Z :=
  let p := lp (seqL n) in let K := KfL p in
  10 * Z.of_N (LpN (P0K (S n + 2))) + 4 + (EvEK p (lin3e23_end.x0N (S n + 2)) + 2 * Z.of_nat (2 * p + 4) + Z.of_N (gBv K)) + Z.of_N (cOvv K).
Theorem room_all n Fb0 : roomNeed n <= Z.of_N Fb0 ->
  lin3d27_death.Kd (P0K (S n + 2)) + lin3d25_comp.Uout (P0K (S n + 2)) + 4 <=
  gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0.
Proof.
  unfold roomNeed, gK. cbv zeta. intro H.
  pose proof (KdU_bnd (P0K (S n + 2)) ltac:(unfold P0K; lia)). lia.
Qed.
Definition roomB (n : nat) (Fb0 : N) : bool := (roomNeed n <=? Z.of_N Fb0) && (4100 <=? Fb0)%N &&
  (EvEK (lp (seqL n)) (lin3e23_end.x0N (S n + 2)) + 6 * Z.of_nat (lp (seqL n)) + 20 <=? Z.of_N Fb0).
Lemma roomB_ok n Fb0 : roomB n Fb0 = true -> roomNeed n <= Z.of_N Fb0 /\ Good0 (S n) (seqL n) Fb0.
Proof.
  unfold roomB. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1, H3. apply N.leb_le in H2. split; [exact H1|]. split; [exact H2 | exact H3].
Qed.
Lemma room3 : roomB 0 lin3e23_val2.Fb00_e2 = true.
Proof. vm_compute. reflexivity. Qed.
End lin3e79_room.

Module lin3e84_odd.
Import lin3r_rules lin3k_phi lin3b1_jump lin3c3_marker lin3d16_seeds lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d38_level0
 lin3e16_child lin3e23_body lin3e23_seq lin3e25_body lin3e56_memo lin3e57_fun lin3e63_step lin3e65_tail lin3e65_use lin3e65_const lin3e65_tp
 lin3e65_lock lin3e67_pre lin3e67_next lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e69_stop lin3e69_size lin3e69_step
 lin3e71_cert lin3e71_step lin3e84_gen.
Local Open Scope Z_scope.
Lemma LN_S q : LN_ (S q) = 4 * LN_ q + 1.
Proof.
  pose proof (lin3e17_law.LpN_Z q) as E1. pose proof (lin3e17_law.LpN_Z (S q)) as E2. fold (LN_ q) in E1. fold (LN_ (S q)) in E2.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia. lia.
Qed.
Lemma Lp_LN q : Z.of_nat (Lp q) = LN_ q.
Proof. unfold LN_. rewrite (LpN_eq q). lia. Qed.
Section Lev.
Variables (m : nat) (l : Lv).
Hypothesis Hm : (1 <= m)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m l.
Local Notation p := (lp l).
Local Notation L := (LN_ (lp l)).
Lemma lev_Q : pk (S m) = S p. Proof. destruct HL as (E & _). lia. Qed.
Lemma lev_U : Uout (S p) = 24 * L /\ Uout p = 6 * L - 2 /\ Kd p = 2 * L - 3 * Z.of_nat p.
Proof.
  destruct HN as (Hp & _ & _ & HC). destruct (cstOK_ok p (lc l) Hp HC) as (EUA & EUB & _ & _ & _ & _ & EKd).
  destruct (levC m l Hm HN HL) as (A & B & _ & _ & _ & _ & D & _). lia.
Qed.
Lemma lev_gA : Z.of_nat (gAn' m) = 24 * L - 266 - 538 * aL m.
Proof.
  destruct lev_U as (EU & _). pose proof (lev_Lp m l Hm HN HL) as HLp. pose proof (lev_pa m l Hm HN HL) as Pa.
  unfold gAn'. rewrite lev_Q, EU. unfold zAk. lia.
Qed.
Lemma lev_Gs : Z.of_nat (tokB1 m - 2) <= Z.of_nat (gAn' m) + Z.of_nat (6 * Lp (pk (S m) - 1)) /\
  Z.of_nat (GsP m) = 6 * L - 298 * aL m - 122.
Proof.
  pose proof lev_gA as EG. pose proof (tokB1_val m) as ET. unfold tokB1Z in ET.
  rewrite <- lin3s2_train.pw2_eq, lev_Q, lin3e74_run.pw2_L, LN_S in ET. fold (aL m) in ET.
  pose proof (lev_Lp m l Hm HN HL) as HLp. pose proof (lev_pa m l Hm HN HL) as Pa.
  assert (E6 : Z.of_nat (6 * Lp (pk (S m) - 1)) = 6 * L).
  { rewrite lev_Q. replace (S p - 1)%nat with p by lia. rewrite Nat2Z.inj_mul, Lp_LN. reflexivity. }
  unfold GsP. split; lia.
Qed.
End Lev.
End lin3e84_odd.
