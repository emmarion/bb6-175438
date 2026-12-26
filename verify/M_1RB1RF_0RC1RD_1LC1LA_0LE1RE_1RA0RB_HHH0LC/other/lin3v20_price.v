From L3 Require lin3b1_jump lin3e105_skel lin3e131_tgw lin3e20_zone lin3e213_pair lin3e220_choice lin3e221_full lin3e222_child lin3e223_cycle lin3e223_place lin3e223_token lin3e224_balance lin3e224_class lin3e224_rear lin3e27_merge lin3e308_factor lin3e308_gate lin3e308_test lin3e35_kap lin3e38_l1c lin3e38_lvl lin3e38_sz lin3e39_sz lin3e42_fast lin3e51_wakef lin3e703_balance lin3e703_open lin3e722_cap lin3e722_gap lin3e723_word lin3e787_stop lin3e92_inv lin3e93_sweep lin3e9_unit lin3f14_gap lin3f15_child lin3f16_price.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e35_kap lin3e223_cycle lin3e224_class lin3e308_gate lin3e308_test lin3e308_factor lin3e221_full lin3e92_inv lin3e787_stop lin3e703_open lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e83_law.Yq lin3e83_law.pK P0K lin3e137_cnt.cntA lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e699_pin.measured.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e20_zone lin3e27_merge lin3e35_kap lin3e38_sz lin3e38_lvl lin3e39_sz lin3e42_fast lin3e223_place lin3e722_cap lin3e722_gap lin3e105_skel lin3e221_full lin3e222_child lin3e223_cycle lin3e223_token lin3e224_rear lin3e224_balance lin3e703_open lin3e703_balance lin3e92_inv lin3f14_gap lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e723_word lin3e131_tgw lin3e51_wakef lin3e213_pair lin3e220_choice lin3e787_stop lin3f15_child lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e699_guard.lastTurn.
From L3 Require Import lin3f16_price.
Lemma spec_gates k i t : (7<=k)%nat -> largeExp k i t -> lin3e787_stop.stopSpec k i t lin3e787_stop.CrossFour ->
 baseGates k i t.
Proof.
 intros K A E.
 pose proof (four_valid _ _ _ A) as V.
 destruct (four_amounts k i t ltac:(lia) A) as (_ & C & _).
 cbv zeta in E. destruct E as (One & Pay & Three & _).
 split;[|exact (conj Pay Three)].
 apply (merge_amount k i t ltac:(lia) (V i t ltac:(lia))).
 apply (lin3e787_stop.crossing_amount k (i+4) (S t) ltac:(lia) (V (i+4)%nat (S t) ltac:(lia))) in Three.
 apply (lin3e787_stop.crossing_amount k i t ltac:(lia) (V i t ltac:(lia))) in One.
 rewrite C in Three. lia.
Qed.
Theorem rear_priceG k bi ui j d s mm :
 (7<=k)%nat -> gates k bi ui -> carryData k bi ui s mm -> baseGates k j d ->
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof.
 intros K7 G CD BG cr.
 assert (K:(3<=k)%nat) by lia.
 destruct (carried_token k _ _ s mm K G CD) as ((T1 & T2) & T3).
 set (X:=bigToken s mm) in *.
 assert (U:3*p4 (upperP k)<=Z.of_N X).
 { assert (0<p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia). lia. }
 pose proof (base_rear k j d X K BG U) as Rear. cbv zeta in Rear. fold cr in Rear.
 destruct (base_rem k j d K BG) as (B1 & _).
 destruct BG as (M1 & M2 & _).
 assert (Q:(S (sizeM k)<=upperP k)%nat).
 { rewrite (proj1 (sizes_upper k)). unfold sizeM,PEof. lia. }
 destruct (lower_room k j d X K (proj1 M1) U) as (_ & Lw & _).
 destruct (ample_guard k (j+2) (S d) _ _ K M2 Q Lw) as (_ & Y).
 change (residueM k (j+2) (2+S d) (lowerGap k j d X)) with cr in Y.
 destruct (gap_child k (upperP k) cr K Q Y) as (_ & Z0 & _). rewrite Z0 in Rear.
 destruct (merged_rem k _ _ K M1) as (a0 & a1 & _).
 destruct (merged_rem k _ _ K M2) as (b0 & b1 & _).
 change (2+S d)%nat with (S (2+d)) in *. rewrite B1 in b0,b1.
 set (a:=remT k j (2+d)) in *. set (b:=fullR k a) in *.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (scale_four k K) as M.
 pose proof (proj1 R) as L. pose proof (A_big _ L) as A.
 destruct (word_cost (PK k) M) as (Cost & Digit).
 pose proof (paid_space (PK k) ltac:(destruct L;lia)) as Sp. rewrite p4_eq in Sp.
 change (Pnx (PK k)) with (upperP k) in Sp.
 destruct (saved_poly_wide _ _ _ _ _ b a _ _ (Z.of_N X-2) A (Nat2Z.is_nonneg (PK k))
   (n_A _ L) (L_A _ L) (og_full _ R) (OGPE_R _ L) b0 b1 a0 a1 Sp Cost ltac:(lia)) as (_ & Pr).
 unfold outputGap in Rear. rewrite <-(psiE0f_eq _ R) in Rear.
 pose proof (lin3e38_l1c.cOvK_4 k K) as Cv. rewrite Cv in Rear.
 rewrite (KR_R _ L) in Rear at 1. rewrite (UK_R _ L) in Rear. unfold psiE0f in Rear.
 assert (Pd:PEc (S (PK k)) (KR (PK k)) true mod 4=0) by (rewrite <-(PEf_eq _ R);unfold PEf;lia).
 assert (Md:exists w,Z.of_nat (PK k)=4*w).
 { apply Nat.mod_divide in M;[|lia]. destruct M as [w E]. exists (Z.of_nat w). lia. }
 set (hh:=Z.of_N (bneed (2*PK k+3))) in *.
 assert (Ev:Z.of_N (N.of_nat cr-bneed (2*PK k+3))=Z.of_nat cr-hh).
 { unfold hh. lia. }
 split.
 - split.
   + apply bchk_fz;[exact (child_length _ (proj1 (proj2 R)))|lia|]. unfold hh in *. lia.
   + rewrite Ev. lia.
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
   rewrite Ev. destruct Md as [w Md]. change (Z.of_nat 3) with 3.
   set (E:=PEc (S (PK k)) (KR (PK k)) true) in *. set (Av:=4^Z.of_nat (PK k)) in *.
   set (L0:=Z.of_N (LpN (PK k))) in *.
   pose proof (Z.div_mod E 4 ltac:(lia)). pose proof (Z.div_mod hh 4 ltac:(lia)).
   pose proof (Z.div_mod (Z.of_N X-2) 4 ltac:(lia)).
   pose proof (Z.div_mod (Z.of_nat cr-hh) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (Z.of_nat cr-hh) 4 ltac:(lia)).
   clear - Rear Md Pd Digit T3 H H0 H1 H2 H3. lia.
Qed.
