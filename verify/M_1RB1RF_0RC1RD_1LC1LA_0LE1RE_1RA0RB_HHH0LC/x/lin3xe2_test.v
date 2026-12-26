From L3 Require lin3e11_dom lin3e20_zone lin3e27_geo lin3e302_slope lin3e305_poly lin3e305_room lin3e305_transfer lin3e309_factors lin3e38_lvl lin3e39_inst lin3e39_sz lin3e40_l3 lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e554_source lin3e555_order lin3e566_law lin3e570_row lin3e573_order lin3e596_price lin3e653_start lin3e659_bound lin3e774_residue lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3i23_rows lin3i43_cut lin3w07_sharp lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w17_two lin3w48_pow lin3w48_c_w18_two lin3w48_c_w17_two lin3w48_c_w36_test lin3w36_third lin3w48_fast lin3w48_c_w12_level lin3w11_rows lin3e41_fin lin3e565_tail lin3w54_wfast lin3e653_find.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e573_order lin3e659_bound.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e42_fast lin3e39_sz lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e40_l3 lin3e437_six lin3e554_source lin3e42_fast lin3e653_start lin3e570_row.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_dom lin3e20_zone lin3e27_geo.
From L3 Require Import lin3e39_inst lin3e786_switch lin3e83_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e659_bound.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone.
From L3 Require Import lin3e786_switch lin3e786_test.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e566_law lin3e40_w4 lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice lin3e227_upper.tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e555_order lin3e573_order lin3e38_lvl lin3e40_w4 lin3e305_room lin3e305_transfer lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_pow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation underN := lin3w48_c_w17_two.underN.
Local Opaque lamT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR lin3e227_upper.tollL Z.pow.
Local Opaque kapLv.
Local Opaque kapT.
Local Transparent rowPrice.
Local Transparent cR base_power.
From L3 Require Import lin3w48_c_w18_two lin3w48_c_w12_level lin3w48_fast lin3e565_tail lin3e41_fin.
From Coq Require Import Bool.
(* lin3xe2_test: the test of an unpaid row at an odd date with a SHARPER floor: 257 lX <= 1024 (gain x mass) instead of 5 lX <= 16 (gain x mass)
   (price >= X/4 is what the law needs; the floor asked was 0.322 bit above that, it is now 0.006 bit).  The row number j is a variable. *)
Definition over4N k j u i : Prop := 257*(lamT (S j)*cR j*base_power k)<=1024*(gainAt (lamT (S j)) u i*KL k j).
Lemma over4_alg l x X kp : 2<=l -> 0<=X -> 1024*kp<=l*X -> 257*(l*X)<=1024*((l-1)*x+kp) -> X<=4*x.
Proof. intros L X0 K H. assert (A:(l-1)*X<=(l-1)*(4*x)) by nia. apply Z.mul_le_mono_pos_l in A;lia. Qed.
Theorem row_over4 k j d r u i : (7<=k)%nat -> isRow k j d r -> (i<=u)%nat -> over4N k j u i -> 4^Z.of_nat (dP d)<=4*valueAt d r u i.
Proof.
 intros K (D & El & Ek & Ep & Em) I H. pose proof (lamT_ge (S j)) as L.
 pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (gain_nn _ u i L) as G.
 assert (M:257*(lamT (S j)*4^Z.of_nat (PL k (S (S j))))<=1024*(gainAt (lamT (S j)) u i*massR k j)).
 { rewrite (size_unit k j). unfold over4N in H.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
   pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C.
   refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ 1024 ltac:(lia) A)).
   refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (Z.le_trans _ _ _ C (Z.eq_le_incl _ _ _)));ring. }
 pose proof (lin3i43_cut.mass_at d r u i D I) as V. rewrite Em,El,Ek in V. rewrite <-V in M. unfold vL in M. rewrite Ep.
 pose proof (kap_tiny k j ltac:(lia)) as Kc.
 change (row_scale k (S j)) with (lamT (S j)*4^Z.of_nat (PL k (S (S j)))) in Kc.
 exact (over4_alg _ _ _ _ L (Z.pow_nonneg 4 _ ltac:(lia)) Kc M).
Qed.
Definition over4T (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (257,0) (topU j X)) (mulD (1024,0) (mulD (gD j U I) (kL k j))).
Theorem over4_test k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> over4T k j U I X=true -> over4N k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold over4N.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 apply (leS_bounds _ _ _ _ (mulU_ok 257 _ _ _ ltac:(lia) N (lit_ub 257 0 ltac:(lia) ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok 1024 _ _ _ (lit_lb 1024 0 ltac:(lia) ltac:(lia)) (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K))) T).
Qed.
Definition over4E (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (257,0) (eTU e)) (mulD (1024,0) (mulD (gDe e U I) (eKL e))).
Lemma over4_e k j U I X : over4E (direct k X j) U I X=over4T k j U I X. Proof. entry over4E over4T. Qed.
Definition oddRowS k (e:ent) (U M X:Z) : bool :=
 (U mod 2=?1) &&& (U+2<=?M) &&& (2*(16*Z.of_nat k+80)<=?U) &&& safeE e (U-1) X &&& over4E e U (U/2) X &&& underE e U (U/2) X
  &&& highE e (U+1) ((U+1)/2) X &&& highE e (U+1) ((U+1)/2-2) X &&& zeroE e (M-1) X.
Lemma and3 (a b:bool) : a &&& b=true -> a=true /\ b=true. Proof. destruct a;[auto|discriminate]. Qed.
Local Open Scope nat_scope.
Theorem odd_rowS k j d r U M X u m : 7<=k -> isRow k j d r -> pK k=X -> Z.of_nat u=U -> Z.of_nat m=M -> oddRowS k (direct k X j) U M X=true ->
 (exists h,u=S h /\ safeN k j h) /\ u mod 2=1 /\ S u<m /\ 2*(16*k+80)<=u /\
 (4^Z.of_nat (dP d)<=4*rowPrice d r u)%Z /\ (rowPrice d r u<=AP (dP d))%Z /\ (rowPrice d r u<lin3e227_upper.tollL (dP d))%Z /\
 (lin3e227_upper.tollL (dP d)<=rowPrice d r (S u))%Z /\ wideMarker d r (S u)+2<=S u/2 /\ 0<wideMarker d r (m-1).
Proof.
 intros K R EX EU EM T. unfold oddRowS in T. do 8 (apply and3 in T;let A:=fresh "A" in destruct T as (T & A)).
 rewrite ?safe_e,?over4_e,?under_e,?high_e,?zero_e in *.
 apply Z.eqb_eq in T. apply Z.leb_le in A5,A6.
 destruct u as [|h];[exfalso;lia|].
 pose proof (lin3w11_rows.half_le (S h)) as Hf. pose proof (lin3w11_rows.half_le (S (S h))) as Hf2.
 assert (E2:Z.of_nat (S h/2)=(U/2)%Z) by (rewrite Nat2Z.inj_div,EU;reflexivity).
 assert (E3:Z.of_nat (S (S h)/2)=((U+1)/2)%Z) by (rewrite Nat2Z.inj_div;f_equal;lia).
 assert (M2:S h mod 2=1) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,EU;exact T).
 assert (Q:4<=S (S h)/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (row_over4 k j _ _ (S h) (S h/2) K R Hf (over4_test k j (S h) (S h/2) _ _ X K EX EU E2 Hf A3)) as Ov.
 destruct (lin3w48_c_w17_two.row_under k j _ _ (S h) (S h/2) K R Hf (lin3w48_c_w17_two.under_test k j (S h) (S h/2) _ _ X K EX EU E2 Hf A2)) as (_ & Cap & Tl).
 split;[exists h;split;[reflexivity|exact (safe_test k j h (U-1)%Z X K EX ltac:(lia) A4)]|].
 split;[exact M2|]. split;[lia|]. split;[lia|]. split;[exact Ov|]. split;[exact Cap|]. split;[exact Tl|]. split.
 { apply (row_paid k j _ _ (S (S h)) K R). exact (high_test k j (S (S h)) (S (S h)/2) (U+1)%Z ((U+1)/2)%Z X K EX ltac:(lia) E3 Hf2 A1). }
 split.
 { apply (row_back k j _ _ (S (S h)) (S (S h)/2-2) K R);[lia|].
   exact (high_test k j (S (S h)) (S (S h)/2-2) (U+1)%Z ((U+1)/2-2)%Z X K EX ltac:(lia) ltac:(rewrite <-E3;lia) ltac:(lia) A0). }
 apply (row_wide k j _ _ (m-1) K R);[lia|]. exact (zero_test k j (m-1) (M-1)%Z X K EX ltac:(lia) A).
Qed.
Lemma oddS_low k e U M X : oddRowS k e U M X=true -> (9<=U)%Z.
Proof. unfold oddRowS. intro T. do 6 (apply and3 in T;destruct T as (T & _)). apply and3 in T. destruct T as (_ & T). apply Z.leb_le in T. lia. Qed.
