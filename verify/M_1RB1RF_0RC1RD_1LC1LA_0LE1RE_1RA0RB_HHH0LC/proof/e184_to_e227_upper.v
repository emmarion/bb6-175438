(* 18 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_z09_cross c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc
 e115_to_e362_gate e126_to_e402_gate e12_to_e17_bval e12_to_e40_clsx e16_to_e16_chk e17_to_f74_low e197_bounds_to_dash e197_to_e213_contact
 e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk
 e33_to_e115_p10 e33_to_e36_yz e35_to_e702_cancel e36_to_e78_old e38_to_e579_speed e40_to_e108_tow e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form
 e89_to_e701_range e92_to_e509_factor m1_to_m2_reent.
From L3 Require lin3e221_loop lin3e224_bounds.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e184_edge.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3m3_child.
Local Open Scope N_scope.
Lemma jump_progress F s k b l n r :
 famOK F -> s <= maxSN F -> 0 < k -> k <= s -> usedFN F s k <= b ->
 cfgR l n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> [S0]^^(N.to_nat b) *> r)
 -[tm]->+ cfgR l (3*N.to_nat k+n) (enc (fst (phiFN F (s-k))))
 (tc (snd (phiFN F (s-k))) *> [S0]^^(N.to_nat (b-usedFN F s k)) *> r).
Proof.
  intros A B C D E. destruct (phi_jump_N _ _ _ _ l n r A B D E) as [t [P R]].
  destruct t; [lia|exact (multistep_progress _ _ _ _ R)].
Qed.
Import String.
Local Open Scope string_scope.
End lin3e184_edge.

Module lin3e221_moves.
Import lin3e36_res lin3e212_short lin3e36_resK lin3e115_entry lin3e212_place lin3e218_pair lin3e218_return lin3e219_cost lin3e219_place lin3e219_path
 lin3e220_front lin3e220_choice lin3e220_path lin3e221_place lin3e221_full lin3e221_partial lin3e221_loop lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition realGap n a v g :=
 gapAfter (level n) (i8K (level n) a) 0 (returnCount n a v g).
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
Lemma real_gap_exact n a v rho k g :
 shortfall (level n) a v rho k ->
 realGap n a v g=after8 n a v rho k g.
Proof.
 intro H. unfold realGap,after8. rewrite (return_exact _ _ _ _ _ g H).
 unfold gapAfter,expense,cost8,fixedCost,level. cbv zeta.
 replace (2+0) with 2 by lia. f_equal. ring.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
Theorem actual_carry n nn a v g h :
 let ka:=level n in let i:=i10K ka a in let w:=realGap n a v g in
 ready_pair n nn a v g h ->
 (2*p4 (depth n)<=Z.of_nat w)%Z /\ mergeOK ka i 1 /\ overOK ka i 1 w /\
 (p4 (depth n)<=Z.of_nat (residueM ka i 3 w))%Z.
Proof.
 intros ka i w (F & J & G & V & _).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (short_start ka nn a v 0inf 0inf K F J G V) as (rho & k & H & _).
 destruct (entry8 ka a K G) as (_ & _ & _ & A).
 destruct (room8 n a v rho k g H A) as (_ & _ & W).
 rewrite <- (real_gap_exact _ _ _ _ _ _ H) in W. fold w in W.
 destruct (entry10 ka a G) as (_ & T).
 destruct (prepare3 ka i K T) as (_ & _ & D).
 destruct T as (U & C & B).
 assert (M:mergeOK ka i 1) by exact (conj (conj D C) (conj U B)).
 exact (conj W (conj M (ample_guard ka i 1 w _ K M (deeper n) W))).
Qed.
Lemma move_place n k nn a m :
 let ka:=level n in
 i0K ka+1<=2*k -> basePair ka k=a -> fitsK ka nn -> a+6<=nn ->
 EntryOKb ka a=true ->
 PairMove n (S k) 0 (Returned m) sameR 1
    (Placed (gapAfter ka (i8K ka a) 0 m)) sameR.
Proof.
 intros ka I A F J G.
 destruct (entry8 ka a ltac:(unfold ka,level;lia) G) as (_ & V & C & _).
 assert (E:basePair ka (S k)=a+2) by (rewrite (proj1 (base_next _ _ I)),A;reflexivity).
 assert (U:i6K ka (basePair ka (S k))=i8K ka a) by (unfold i6K,i8K;lia).
 rewrite <-U. apply (PlaceMove n (S k) nn 0 m);[exact F|fold ka;lia|].
 fold ka. rewrite U. exact (conj V C).
Qed.
Lemma move_full n k nn a w :
 let ka:=level n in let i:=i10K ka a in
 i0K ka+1<=2*k -> basePair ka k=a -> fitsK ka nn -> a+8<=nn ->
 mergeOK ka i 1 -> overOK ka i 1 w ->
 PairMove n (S (S k)) 1 (Placed w) sameR 1
   (Returned (countM ka i 3)) (frozenM ka i 1 w).
Proof.
 intros ka i I A F J G O.
 assert (E:basePair ka (S (S k))=a+4) by (unfold basePair in *;lia).
 assert (U:i6K ka (basePair ka (S (S k)))=i) by (unfold i6K,i,i10K;lia).
 rewrite <-U. apply (FullMove n (S (S k)) nn 1 w);fold ka;[exact F|lia|rewrite U;exact G|rewrite U;exact O].
Qed.
Theorem first_moves n k nn nn' a v g h :
 let ka:=level n in let i:=i10K ka a in let w:=realGap n a v g in
 i0K ka+1<=2*k -> basePair ka k=a ->
 ready_pair n nn a v g h -> fitsK ka nn' -> a+8<=nn' ->
 PairMove n k 0 (Placed (tailgap ka a v)) (rearTrains n g h)
      0 (Returned (returnCount n a v g)) (suffix8 n a v g h) /\
 PairMove n (S k) 0 (Returned (returnCount n a v g)) sameR
      1 (Placed w) sameR /\
 PairMove n (S (S k)) 1 (Placed w) sameR
      1 (Returned (countM ka i 3)) (frozenM ka i 1 w).
Proof.
 intros ka i w I A R F J.
 destruct (actual_carry _ _ _ _ _ _ R) as (_ & U & O & _).
 split;[rewrite <-A;apply (ShortMove n k nn v g h);fold ka;rewrite A;exact R|].
 split;[apply (move_place n k nn' a);[exact I|exact A|exact F|lia|exact (proj1 (proj2 (proj2 R)))]|].
 exact (move_full n k nn' a w I A F J U O).
Qed.
End lin3e221_moves.

Module lin3e221_next.
Import lin3e35_kap lin3e36_res lin3e36_resK lin3e115_entry lin3e211_gate lin3e92_crossz lin3e83_law lin3e94_reg lin3e92_inv lin3e220_front
 lin3e220_choice lin3e221_place lin3e221_full lin3e221_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition smallIndex ka i j :=
 (4*Z.of_nat i+2*Z.of_nat j+2*Z.of_nat ka+15<=pK ka)%Z.
Lemma regular_index ka i t :
 3<=ka -> valOKh ka i (2+t) -> smallIndex ka i (2+t) -> mergeOK ka i t.
Proof.
 intros K V B. unfold smallIndex in B.
 assert (X:expOK i (2+t)) by (unfold expOK,valOKh in *;lia).
 split.
 - split;[exact (valOKh_valOK ka K _ _ V)|].
   apply (cap_exp ka K);[lia|exact X|exact B].
 - split;[exact V|]. unfold bandR. apply Z.leb_le.
   apply (proj1 (bandT_rem ka K i (2+t) ltac:(lia) X)).
   apply (band_exp ka K);[lia|exact X|lia].
Qed.
Theorem next_placement_guard n k nn t :
 let ka:=level n in let i:=2*k+1 in
 i0K ka+1<=2*k -> fitsK ka nn -> basePair ka k+6<=nn ->
 mergeOK ka i t -> smallIndex ka (i+2) (2+t) ->
 PairMove n (S k) t (Returned (countM ka i (2+t))) sameR
   (S t) (Placed (gapAfter ka (i+2) t (countM ka i (2+t)))) sameR.
Proof.
 intros ka i I F J (_ & V & _) B.
 assert (E:i6K ka (basePair ka (S k))=i+2) by
    (rewrite (proj2 (base_next ka (S k) ltac:(lia)));unfold i;lia).
 destruct (regular_index ka (i+2) t ltac:(unfold ka,level;lia)
    ltac:(unfold valOKh in *;lia) B) as (A & _).
 rewrite <-E. apply (PlaceMove n (S k) nn);fold ka.
 - exact F.
 - rewrite (proj1 (base_next _ _ I)). lia.
 - rewrite E. exact A.
Qed.
Definition w14 := gapAfter 5 13 1 (countM 5 11 3).
Lemma fit14 : fitsK 5 11.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma range_five i j : i<=15 -> j<=4 -> smallIndex 5 i j.
Proof.
 intros I J. unfold smallIndex,pK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma move14 :
 PairMove 1 6 1 (Returned (countM 5 11 3)) sameR 2 (Placed w14) sameR.
Proof.
 destruct (entry10 _ _ gate5) as (_ & T).
 destruct (prepare3 5 11 ltac:(lia) T) as (_ & _ & D).
 destruct T as (V & C & B).
 exact (next_placement_guard 1 5 11 1 ltac:(change (5<=10);lia)
   fit14 (le_n 11) (conj (conj D C) (conj V B)) (range_five 13 3 ltac:(lia) ltac:(lia))).
Qed.
Lemma merge15 : mergeOK 5 15 2.
Proof.
 apply regular_index;[lia| |apply range_five;lia].
 unfold valOKh. change (20<=60-6-8*2)%Z. lia.
Qed.
End lin3e221_next.

Module lin3e222_pair.
Import lin3e35_cst lin3r_rules lin3k_phi lin3b1_jump lin3e35_kap lin3e212_merge lin3e36_resK lin3e213_pair lin3e115_entry lin3e92_crossz lin3e92_inv
 lin3e35_size lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_blocks lin3e221_cross lin3e221_place
 lin3e221_full lin3e221_loop lin3e222_values.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition produced ka i t :=
 gapAfter ka (i+4) (S t) (countM ka (i+2) (S (2+t))).
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
Lemma computed_gap ka i t :
 3<=ka -> enables ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 Z.of_nat (produced ka i t)=cycleGap ka i (2+t).
Proof.
 intros K (V & C) (U & D).
 change (valOK ka (i+2) (S (2+t))) in V.
 destruct (remT_range ka K (i+2) (S (2+t)) (Nat.le_trans 2 (2+t) (S (2+t)) ltac:(lia) ltac:(lia))
   ltac:(unfold expOK,valOK in *;lia) C) as (A & _).
 assert (Y:(0<=remT ka (i+2) (S (2+t)))%Z) by lia.
 pose proof (carry_funds _ _ _ K Y) as F.
 destruct (remT_range ka K (i+4) (2+S t) ltac:(lia)
   ltac:(unfold expOK,valOK in *;lia) D) as (B & _).
 destruct (can_place ka (i+4) (S t) _ F ltac:(lia)) as (_ & E).
 unfold produced,cycleGap. rewrite (UK_K ka K).
 unfold sufficient,countM in F. unfold countM,expense,fixedCost in E. unfold countM.
 replace (2+S t) with (S (2+t)) in E by lia.
 unfold gainM in F,E |- *. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
Lemma next_test ka i t :
 3<=ka -> mergeOK ka i t -> mergeOK ka (i+2) (S t) ->
 enables ka (i+4) (S t) -> mergeOK ka (i+6) (S (S t)) ->
 childOK ka (i+6) (S (S (2+t))) (produced ka i t).
Proof.
 intros K ((_ & C) & V & _) (M & _) P (_ & _ & B).
 apply lin3e703_bound.extended_test;[exact K|lia|exact V|exact C| |apply computed_gap;assumption].
 replace (S (S (2+t))) with (2+S (S t)) by lia. unfold bandR in B. apply Z.leb_le in B.
 pose proof (Z.pow_nonneg 4 (Z.of_nat (PK ka)) ltac:(lia)) as F.
 change (12*Z.of_nat (PK ka)+16+4*remT ka (i+6) (2+S (S t))<=4^Z.of_nat (PK ka))%Z in B.
 change (12*Z.of_nat (PK ka)+16+4*remT ka (i+6) (2+S (S t))<=20*4^Z.of_nat (PK ka))%Z. lia.
Qed.
Definition olderGap ka g r := WOv (sizeM ka) *> [S0]^^g *> r.
Theorem carry_pair n N k nn t w g l r c :
 let ka:=level n in let b:=basePair ka k in let i:=i6K ka b in let j:=2+t in
 2*S k<=N -> fitsK ka nn -> b+4<=nn ->
 mergeOK ka i t -> childOK ka i j w -> (ccUK ka<=Z.of_nat g)%Z ->
 PairInv n N k t (Placed w) l (olderGap ka g r) c ->
 (0<signedM ka i j w)%Z /\
 exists s m, childNumbers ka i j w s m /\
 c -[tm]->+ ascent ka (pending ka N (S k) l) (blocks ka i t) s m g r.
Proof.
 intros ka b i j J F Y (E & V & B) A G (I & _ & X & W & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka in I,X,W |- *. fold b in X |- *.
 change (4100<=w) in W.
 rewrite (split_pending _ _ _ _ I J). fold b.
 set (L:=pending ka N (S k) l). set (R:=olderGap ka g r).
 pose proof (hl_K ka K) as H.
 destruct (cross_all ka nn b t L (trainS (PK ka) (N.of_nat w) R)
   (6*LpN (PK ka)) K F Y X E ltac:(clear - H;lia)) as (Z0 & S1 & U & D & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P
   by (rewrite LpN_eq;lia).
 fold i j in Z0,S1,U,D,P.
 destruct (regular_merge ka i j L (blocks ka i t) w R _ _ K ltac:(unfold j;lia)
   V B W Z0 S1 U D) as (rho & m & M & T).
 destruct (frozen_carry ka i j w rho m g L (blocks ka i t) r K W M A G) as (O & s & x & C & Q).
 split;[exact O|]. exists s,x. split;[exact C|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ T Q)).
Qed.
End lin3e222_pair.

Module lin3e222_five.
Import lin3e213_train lin3e35_kap lin3e36_res lin3e36_resK lin3e213_pair lin3e203_parent lin3e216_five lin3e216_room lin3e218_pair lin3e218_return
 lin3e92_inv lin3e35_wok lin3e220_choice lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e221_loop lin3e221_moves
 lin3e221_next lin3e222_pair lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma small_four i t : 9<=i<=15 -> t<=2 -> 8*t+26<=4*i -> mergeOK 5 i t.
Proof.
 intros I T D. apply regular_index;[lia| |apply range_five;lia].
 unfold valOKh. change (2*Z.of_nat (hK 5)+2)%Z with 20%Z. lia.
Qed.
Local Opaque lin3e221_place.gapAfter countM residueM realGap signedM afterChild.
Lemma test15 : childOK 5 15 4 w14.
Proof.
 exact (next_test 5 9 0 ltac:(lia)
   (small_four 9 0 ltac:(lia) ltac:(lia) ltac:(lia))
   (small_four 11 1 ltac:(lia) ltac:(lia) ltac:(lia))
   (proj1 (small_four 13 1 ltac:(lia) ltac:(lia) ltac:(lia))) merge15).
Qed.
Lemma fit16 : fitsK 5 13.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Definition behind v g := residueM 5 11 3 (realGap 1 1 v g).
Lemma pay_bound ka z g : 3<=ka -> S (S (sizeM ka))<=z ->
 (p4 z<=Z.of_nat g)%Z ->
 (ccUK ka<=Z.of_nat g)%Z /\ (p4 z<=2*Z.of_nat (afterChild ka g))%Z.
Proof.
 intros K T Z0.
 destruct (gap_child ka z g K ltac:(lia) Z0) as (C & E & R).
 split;[exact C|].
 pose proof (ccU_K ka K) as X.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as L.
 rewrite <-p4_eq,<- (proj1 (width_eq ka)) in L.
 pose proof (compare_p4 _ _ T) as Y. rewrite !fourS in Y.
 fold (childWidth ka) in X,E. clear - E X Y L Z0. lia.
Qed.
Lemma deep_enough n : S (S (sizeM (level n)))<=depth n.
Proof. unfold level,depth,height,sizeV. lia. Qed.
Lemma pay16 v g h : ready_pair 1 5 1 v g h ->
 (ccUK 5<=Z.of_nat (behind v g))%Z /\
 (p4 (depth 1)<=2*Z.of_nat (afterChild 5 (behind v g)))%Z.
Proof.
 intro H. destruct (actual_carry _ _ _ _ _ _ H) as (_ & _ & _ & Z0).
 exact (pay_bound (level 1) _ _ ltac:(unfold level;lia) (deep_enough 1) Z0).
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque P0K sizeM PK depth above childWidth lin3e137_cnt.cntA lin3e78_old.chk.
End lin3e222_five.

Module lin3e223_cycle.
Import lin3r_rules lin3e36_res lin3e36_resK lin3e213_pair lin3e115_entry lin3e220_choice lin3e222_child lin3e221_blocks lin3e221_place lin3e221_full
 lin3e221_loop lin3e222_values lin3e222_pair lin3e222_five lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition gates ka i t :=
 mergeOK ka i t /\ mergeOK ka (i+2) (S t) /\
 enables ka (i+4) (S t) /\ mergeOK ka (i+6) (S (S t)).
Definition cycleRear ka i t W := residueM ka (i+2) (S (2+t)) W.
Definition fourMore k := S (S (S (S k))).
Theorem finish_cycle n N k nn t W l r c z :
 let ka:=level n in let b:=basePair ka k in let i:=i6K ka b in
 i0K ka+1<=2*k -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 gates ka i t -> S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 PairInv n N (S k) (S t) (Placed W) l r c ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 (p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 (0<signedM ka (i+6) (S (S (2+t))) w)%Z /\
 exists s m, childNumbers ka (i+6) (S (S (2+t))) w s m /\
 c -[tm]->+ ascent ka (pending ka N (fourMore k) l)
   (blocks ka (i+6) (S (S t))) s m g r.
Proof.
 intros ka b i I J F Y (A & B & C & D) U R H g w.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (next_test ka i t K A B C D) as T.
 destruct (ample_guard ka _ _ _ z K B ltac:(lia) R) as (O & V).
 destruct (pay_bound ka z g K U V) as (Pay & Bound).
 unfold fourMore in J.
 assert (E1:basePair ka (S k)=b+2) by exact (proj1 (base_next _ _ I)).
 assert (E2:basePair ka (S (S k))=b+4) by (unfold basePair,b in *;unfold basePair in *;(clear - E1 I ka;lia)).
 assert (E3:basePair ka (S (S (S k)))=b+6) by (unfold basePair,b in *;unfold basePair in *;(clear - E1 E2 I ka;lia)).
 assert (L1:i6K ka (basePair ka (S k))=i+2) by (unfold i,i6K;lia).
 assert (L2:i6K ka (basePair ka (S (S k)))=i+4) by (unfold i,i6K;(clear - E2 b ka;lia)).
 assert (L3:i6K ka (basePair ka (S (S (S k))))=i+6) by (unfold i,i6K;lia).
 assert (M:PairMove n (S k) (S t) (Placed W) sameR (S t)
   (Returned (countM ka (i+2) (S (2+t)))) (frozenM ka (i+2) (S t) W)).
 { rewrite <-L1. apply (FullMove n (S k) nn);fold ka;[exact F|lia|rewrite L1;exact B|rewrite L1;exact O]. }
 destruct (pair_step n N (S k) _ _ _ _ _ _ l r c ltac:(lia) M H)
   as (x & P & H1).
 assert (M2:PairMove n (S (S k)) (S t) (Returned (countM ka (i+2) (S (2+t)))) sameR
    (S (S t)) (Placed w) sameR).
 { unfold w,produced. rewrite <-L2. apply (PlaceMove n (S (S k)) nn);fold ka;
     [exact F|lia|rewrite L2;exact C]. }
 destruct (pair_step n N (S (S k)) _ _ _ _ _ _ _ (olderGap ka g r) x ltac:(clear - J;lia) M2 H1)
   as (y & Q & H2).
 pose proof (carry_pair n N (S (S (S k))) nn (S (S t)) w g l r y J F) as Last.
 fold ka in Last. rewrite L3 in Last.
 destruct (Last ltac:(lia) D T Pay H2) as (Sign & s & m & Numbers & Path).
 split;[exact Bound|]. split;[exact Sign|]. exists s,m.
 exact (conj Numbers (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q Path))).
Qed.
End lin3e223_cycle.

Module lin3e223_place.
Import lin3e17_val lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3r13_psi lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e212_merge
 lin3e201_apply lin3e216_room lin3e218_return lin3e12_place lin3s3_ret lin3e219_path lin3e9_unit lin3e9_inv lin3e222_guard lin3e222_child
 lin3e221_loop lin3e38_sz lin3e16_turn lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition upperP ka := Pnx (PK ka).
Lemma upperSize ka : above ka = S (upperP ka).
Proof. unfold above,childWidth,upperP,Pnx. lia. Qed.
Lemma deep_upper n : (upperP (level n)+5<=depth n)%nat.
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _).
 unfold lin3e197_dash.wide in E. rewrite depth_formula. unfold upperP,Pnx,PK,level. lia.
Qed.
Definition upperCost p s :=
 Z.of_N (bOf (S p) s)+(8*Z.of_N (LpN p)-3*Z.of_nat p-4).
Lemma expense_limit p s : RegSz p -> (s<=2*LpN (S p))%N ->
 0<=8*Z.of_N (LpN p)-3*Z.of_nat p-4 /\ upperCost p s<=48*p4 p.
Proof.
 intros K S1. pose proof (proj1 K).
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as A.
 pose proof (L_A p K) as L. rewrite <-p4_eq in A,L.
 pose proof (lin3e17_law.LpN_Z (S p)) as R. rewrite <-p4_eq,!fourS in R.
 unfold upperCost. rewrite (bOf_psi _ _ S1), uE_zero,(cQ_R p K),(psiO_R p K).
 unfold psi. lia.
Qed.
Definition gapUpper p s G := Z.to_nat (Z.of_nat G-upperCost p s).
Lemma enough_upper p s G z :
 RegSz p -> (s<=2*LpN (S p))%N -> (p+5<=z)%nat -> p4 z<=2*Z.of_nat G ->
 let y:=gapUpper p s G in
 p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat G-upperCost p s /\
 placeB p s (N.of_nat G)=Some (N.of_nat y).
Proof.
 intros K S1 Q T y. destruct (expense_limit p s K S1) as (U & C).
 pose proof (compare_p4 (S (S (S (S (S p))))) z ltac:(lia)) as Y.
 rewrite !fourS in Y. pose proof (four_pos z).
 assert (E:Z.of_nat y=Z.of_nat G-upperCost p s) by (unfold y,gapUpper;lia).
 split;[lia|]. split;[exact E|].
 unfold upperCost in E. unfold placeB.
 rewrite (proj2 (N.leb_le _ _) S1),(proj2 (N.leb_le (bOf (S p) s) (N.of_nat G)) ltac:(lia)).
 cbn [andb]. cbv zeta. rewrite (UoN_R p K),(KdC_R p K).
 rewrite (proj2 (Z.leb_le _ _)) by lia. f_equal. lia.
Qed.
Definition bigToken s n := (6+3*s+n)%N.
Definition upperWalk ka l Xs X y r :=
 let p:=upperP ka in
 walkS l (X::Xs) (N.of_nat (6*Lp p+2)) (trainS p (N.of_nat y) r).
Theorem place_upper ka l Xs s n g r z :
 (3<=ka)%nat -> (s<=2*LpN (above ka))%N -> (upperP ka+5<=z)%nat ->
 p4 z<=2*Z.of_nat (afterChild ka g) ->
 let y:=gapUpper (upperP ka) s (afterChild ka g) in
 p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s /\
 ascent ka l Xs s n g r -[tm]->+ upperWalk ka l Xs (bigToken s n) y r.
Proof.
 intros K S1 D G y. rewrite upperSize in S1.
 pose proof (regP2 ka K) as H. fold (upperP ka) in H.
 destruct (enough_upper _ _ _ _ H S1 D G) as (Y & B & P).
 split;[exact Y|]. split;[exact B|].
 pose proof (proj1 H) as T.
 pose proof (e12_placeB (upperP ka) s n _ _ (ls l (btoks Xs)) r ltac:(lia) P) as R.
 rewrite !Nat2N.id, dts_train, lin3d31_orbit.phiO_N in R by lia.
 unfold ascent,upperWalk,walkS,trainS. rewrite upperSize,!Nat2N.id.
 cbn [btoks flat_map]. rewrite ls_app3. unfold bigToken.
 replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by lia.
 exact R.
Qed.
End lin3e223_place.

Module lin3e223_token.
Import lin3e35_cst lin3b1_jump lin3r13_psi lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e213_pair lin3e214_end lin3e216_room lin3e92_crossz
 lin3e83_law lin3e92_inv lin3e16_child lin3e27_law lin3e222_guard lin3e222_child lin3e221_blocks lin3e222_values lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma sizes_upper ka :
 upperP ka=(sizeM ka+sizeM ka)%nat /\ (childWidth ka+2)%nat=S (sizeM ka).
Proof. unfold upperP,sizeM,Pnx,PEof,childWidth. lia. Qed.
Lemma width_large ka : (3<=ka)%nat -> 100*Z.of_nat (sizeM ka)<=p4 (sizeM ka).
Proof.
 intro K. rewrite p4_eq. apply lin3e38_lvk.p4_lin. unfold sizeM,PEof,PK. lia.
Qed.
Lemma square_lower q a x : 5<=q -> 100*q<=a -> 2*(x+(4*q+8))<=5*a ->
 45*(a*a)<=22*(4*a)^2-120*(q-1+3)*(4*a+1)-127-30*(4*a)*x.
Proof.
 intros Q A X.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (60*a) ltac:(lia) X). nia.
Qed.
Theorem upper_token ka i j w s m :
 (3<=ka)%nat -> childOK ka i j w -> childNumbers ka i j w s m ->
 3*p4 (upperP ka)<=Z.of_N (bigToken s m) /\
 15*(Z.of_N (bigToken s m)-6)=childPsi15 ka i j w+5*childMass3 ka i j w.
Proof.
 intros K (_ & B & _) (S1 & E & M).
 split.
 - rewrite (proj1 (sizes_upper ka)),p4plus.
   rewrite <- (proj2 (width_eq ka)),<-p4_eq in B.
   unfold childTest in B. rewrite <- (proj2 (width_eq ka)) in B.
   change (2*(psiIn ka i j-(Z.of_nat w-4)+(4*Z.of_nat (sizeM ka)+8))<=5*p4 (sizeM ka)) in B.
   assert (Q:5<=Z.of_nat (sizeM ka)) by (unfold sizeM,PEof,PK;lia).
   pose proof (square_lower _ _ _ Q (width_large ka K) B) as T.
   unfold childPsi15,CD in E. fold (childWidth ka) in E.
   unfold FF in E. rewrite (proj2 (sizes_upper ka)),<-p4_eq,fourS in E.
   replace (Z.of_nat (childWidth ka)) with (Z.of_nat (sizeM ka)-1) in E
      by (pose proof (proj1 (width_eq ka));lia).
   unfold psi in E. unfold bigToken. clear - E T. lia.
 - unfold psi in E. unfold bigToken. clear - E M. lia.
Qed.
Definition lowerGap ka i t X :=
 Z.to_nat (Z.of_N X+2-32*Z.of_N (LpN (PK ka))+12*Z.of_nat (PK ka)+4*remT ka i (2+t)).
Theorem lower_room ka i t X :
 (3<=ka)%nat -> enables ka i t -> 3*p4 (upperP ka)<=Z.of_N X ->
 let w:=lowerGap ka i t X in
 (4098<=X)%N /\ 2*p4 (upperP ka)<=Z.of_nat w /\
 3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t).
Proof.
 intros K (V & C) Y w.
 assert (E:expOK i (2+t)) by (unfold expOK,valOK in *;lia).
 destruct (remT_range ka K i (2+t) ltac:(lia) E C) as (T & _).
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) E) as D.
 rewrite (KR_K ka K) in D.
 pose proof (compare_p4 (S (S (S (PK ka)))) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
 rewrite !fourS in U. pose proof (lin3e17_law.LpN_Z (PK ka)) as L.
 rewrite <-p4_eq,fourS in L.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as G.
 change (4096<=p4 (upperP ka)) in G.
 unfold w,lowerGap. lia.
Qed.
End lin3e223_token.

Module lin3e223_lower.
Import lin3e17_val lin3r_rules lin3r_round lin3k_phi lin3c3_marker lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e36_resK lin3e115_entry
 lin3e216_room lin3e83_law lin3s3_ret lin3e92_inv lin3e92_climb lin3e9_inv lin3e220_front lin3e221_blocks lin3e221_place lin3e223_place lin3e223_token
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition nextRear ka y r :=
 mk6 *> [S0]^^(6*Lp (upperP ka)) *> trainS (upperP ka) (N.of_nat y) r.
Lemma decode_old ka i t Bs :
 map Z.of_N (rev Bs)=values ka i t -> Bs=blocks ka i t.
Proof.
 intro E. unfold blocks. rewrite <-E,map_map.
 replace (map (fun x => Z.to_N (Z.of_N x)) (rev Bs)) with (rev Bs).
 - rewrite rev_involutive. reflexivity.
 - symmetry. rewrite <- (map_id (rev Bs)) at 2. apply map_ext. intro x. apply N2Z.id.
Qed.
Theorem lower_placement ka nn b t X y l r :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 let i:=i6K ka b in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 exists c', upperWalk ka (two_more ka b l) (blocks ka (i4K ka b) t) X y r -[tm]->+ c' /\
 pairState ka (b+2) (S t) (Placed w) l (nextRear ka y r) c'.
Proof.
 intros K F J A E U i w.
 destruct (lower_room _ _ _ _ K E U) as (X0 & W & G).
 pose proof (floor_out _ _ _ _ K F J E) as T.
 destruct (enable_down _ _ _ 2 K E ltac:(lia)) as (V & C).
 destruct (first_gap ka nn b K F J V C) as (g & H & D).
 set (X1:=Z.to_N (tok1 ka (i4K ka b))).
 set (Xs:=map Z.to_N (map (tokJ ka (i4K ka b)) (seq 2 t))).
 destruct (decode_blocks _ _ _ K A) as (L & EX & EY).
 fold X1 Xs in L,EX,EY.
 set (k:=6*Lp (upperP ka)).
 set (R:=trainS (upperP ka) (N.of_nat y) r).
 destruct (place_last ka nn b l [] (repeat Tp (S k)) R X1 Xs X t g w (remT ka i 2)
    K F J (Forall_nil _) eq_refl L EX EY X0 ltac:(rewrite EX;exact H) D
    (proj1 E) (proj2 E) G) as (Bs & z & Y & Z0 & Run).
 fold (i6K ka b) in Y,Z0,Run. fold i in Y,Z0,Run,W,T.
 pose proof (decode_old ka i t Bs Y) as B. subst Bs.
 assert (Q:z=Z.to_N (tokJ ka i (2+t))) by (clear - Z0;lia). subst z.
 fold w in W. split;[exact W|].
 exists (walking ka (b+2) (S t) (Placed w) l (nextRear ka y r)).
 split.
 - unfold upperWalk. fold R.
   assert (Eq:N.to_nat (N.of_nat (6*Lp (upperP ka)+2))=S (S k))
     by (clear - k;unfold k;lia).
   rewrite (walkS_chr _ _ _ _ k Eq).
   replace (X::blocks ka (i4K ka b) t) with (rev (X1::Xs++[X])).
   2:{ change (rev ((X1::Xs)++[X])=X::blocks ka (i4K ka b) t).
       rewrite rev_app_distr. reflexivity. }
   unfold walking. change (i4K ka (b+2)) with i. rewrite more_block.
   unfold walkS,trainS,nextRear. rewrite !Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
   rewrite dts_train in Run by (unfold PK;lia).
   rewrite <- (lin3d40_hp.rs_rep (6*Lp (upperP ka)) (trainS (upperP ka) (N.of_nat y) r)).
   exact Run.
 - split;[exact T|]. split;[|reflexivity].
   change (4100<=w).
   pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
   change (4096<=p4 (upperP ka))%Z in O. clear - W O. lia.
Qed.
End lin3e223_lower.

Module lin3e223_return.
Import lin3r_rules lin3e36_res lin3e36_resK lin3e115_entry lin3e218_return lin3e222_guard lin3e222_child lin3e221_blocks lin3e221_place lin3e221_loop
 lin3e222_values lin3e223_place lin3e223_token lin3e223_lower lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition upperRemainder ka s g :=
 gapUpper (upperP ka) s (afterChild ka g).
Definition upperReturn ka i t s m := lowerGap ka i t (bigToken s m).
Theorem carry_return n N k nn t w s m g l r :
 let ka:=level n in let b:=basePair ka k in
 let i:=i6K ka b in let a:=i4K ka b in
 i0K ka+1<=2*k -> 2*S k<=N -> fitsK ka nn -> b+4<=nn ->
 token_floor ka a t -> enables ka i t ->
 childOK ka a (2+t) w -> childNumbers ka a (2+t) w s m ->
 (p4 (depth n)<=2*Z.of_nat (afterChild ka g))%Z ->
 let y:=upperRemainder ka s g in let W:=upperReturn ka i t s m in
 (p4 (depth n)<=3*Z.of_nat y)%Z /\
 (2*p4 (upperP ka)<=Z.of_nat W)%Z /\
 exists c, ascent ka (pending ka N k l) (blocks ka a t) s m g r -[tm]->+ c /\
 PairInv n N (S k) (S t) (Placed W) l (nextRear ka y r) c.
Proof.
 intros ka b i a I J F D T E C H R y W.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (place_upper ka (pending ka N k l) (blocks ka a t) s m g r (depth n)
    K (proj1 H) (deep_upper n) R) as (B & _ & P).
 destruct (upper_token _ _ _ _ _ _ K C H) as (X & _).
 destruct (lower_placement ka nn b t _ y (pending ka N (S k) l) r
    K F D T E X) as (V & c & Q & U).
 split;[exact B|]. split;[exact V|]. exists c.
 rewrite (split_pending ka N k l I J) in P |- *.
 split;[exact (progress_trans _ _ _ _ P Q)|].
 unfold PairInv. cbv zeta. fold ka. rewrite (proj1 (base_next _ _ I)).
 split;[lia|exact (conj J U)].
Qed.
End lin3e223_return.

Module lin3e223_eight.
Import lin3r_rules lin3e36_res lin3e20_zone lin3e36_resK lin3e213_pair lin3e115_entry lin3e218_return lin3e220_choice lin3e222_guard lin3e222_child
 lin3e221_blocks lin3e221_loop lin3e222_values lin3e222_pair lin3e223_place lin3e223_token lin3e223_lower lin3e223_return lin3e223_cycle lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition newGap ka i t s m := cycleRear ka i t (upperReturn ka i t s m).
Theorem first_cycle n N k nn t w s m g l r :
 let ka:=level n in let b:=basePair ka k in
 let i:=i6K ka b in let a:=i4K ka b in
 i0K ka+1<=2*k -> 2*fourMore k<=N -> fitsK ka nn -> b+10<=nn ->
 token_floor ka a t -> gates ka i t ->
 childOK ka a (2+t) w -> childNumbers ka a (2+t) w s m ->
 (p4 (depth n)<=2*Z.of_nat (afterChild ka g))%Z ->
 let y:=upperRemainder ka s g in let G:=newGap ka i t s m in
 let W:=produced ka i t in let R:=nextRear ka y r in
 (p4 (depth n)<=3*Z.of_nat y)%Z /\
 (p4 (upperP ka)<=2*Z.of_nat (afterChild ka G))%Z /\
 (0<signedM ka (i+6) (S (S (2+t))) W)%Z /\
 exists u v, childNumbers ka (i+6) (S (S (2+t))) W u v /\
 ascent ka (pending ka N k l) (blocks ka a t) s m g r -[tm]->+
 ascent ka (pending ka N (fourMore k) l) (blocks ka (i+6) (S (S t))) u v G R.
Proof.
 intros ka b i a I J F D T E C H A y G W R.
 assert (U:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (carry_return n N k nn t w s m g l r I ltac:(unfold fourMore in J;lia)
   F ltac:(fold ka b;lia) T (proj1 (proj1 E)) C H A) as (B & L & c & P & Y).
 destruct (finish_cycle n N k nn t (upperReturn ka i t s m) l R c (upperP ka)
   I J F D E U L Y) as (Z0 & S0' & u & v & Num & Q).
 split;[exact B|]. split;[exact Z0|]. split;[exact S0'|].
 exists u,v. exact (conj Num (progress_trans _ _ _ _ P Q)).
Qed.
End lin3e223_eight.

Module lin3e224_balance.
Import lin3e94_reg lin3e37_lean lin3e92_inv lin3e220_merge lin3e38_cyc lin3e35_hcr lin3e222_guard lin3e222_child lin3e222_values lin3e222_pair
 lin3e223_cycle lin3e38_k2 lin3e32_scal.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition upperSlope ka :=
 2*FFK ka*(266863875*AvK ka-1046525) - 1021*AvK ka+4.
Definition upperBase ka x :=
 4+CONK ka+267911425*x+1050633*crK ka.
Definition upperBalance ka x x' :=
 upperBase ka x+upperSlope ka*(x'-x).
Definition fullR ka x := 1021*x+4*crK ka.
Definition placeR ka x := 256*fullR ka x+crK ka.
Definition childR ka x := 1021*placeR ka x+4*crK ka.
Definition deltaIn ka x :=
 AvK ka*childR ka x+PEK ka-
 ((AvK ka+1)*fullR ka x+OGK ka-4-KKv ka+4*placeR ka x-UKKv ka-4).
Definition outputPsi ka x := CDK ka-30*FFK ka*deltaIn ka x.
Definition outputMass ka x :=
 3*((AvK ka+1)*childR ka x+OGK ka-3-deltaIn ka x)+
 2*FFK ka+12*PczK ka+55.
Definition outputGap ka x X :=
 X-2-4-KKv ka+4*x-UKKv ka-4-
 (AvK ka*fullR ka x+PEK ka-psiE0K ka)-cOvK ka-ccUK ka.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
Lemma affine_balance ka x y X :
 (3<=ka)%nat ->
 15*(X-6)=outputPsi ka x+5*outputMass ka x ->
 15*upperBalance ka x y=
 15*outputGap ka y X-outputPsi ka y+15*psiO0K ka-15*uEcQK ka.
Proof.
 intros K E. replace (15*outputGap ka y X) with
  (15*(X-6)+15*outputGap ka y 6) by (unfold outputGap;lia).
 rewrite E. unfold upperBalance,upperBase,upperSlope,CONa,outputGap,outputMass,
 outputPsi,deltaIn,childR,placeR,fullR.
 rewrite (FF_Lf ka K). ring.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
Lemma three_rem ka i t : (3<=ka)%nat -> gates ka i t ->
 let j:=(2+t)%nat in let x:=remT ka i j in
 remT ka (i+2) (S j)=fullR ka x /\ remT ka (i+4) (S j)=placeR ka x /\
 remT ka (i+6) (S (S j))=childR ka x.
Proof.
 intros K ((_ & H & _) & _) j x.
 assert (E:expOK i j) by (unfold j,expOK,valOKh in *;lia).
 assert (A:remT ka (i+2) (S j)=fullR ka x).
 { unfold fullR,x. rewrite <- reOf_val. symmetry. apply (remT_re ka K);[unfold j;lia|exact E]. }
 assert (B:remT ka (i+4) (S j)=placeR ka x).
 { replace (i+4)%nat with (i+2+2)%nat by lia.
   rewrite <- (remT_f ka K) by (unfold j,expOK in *;lia).
   rewrite A. unfold placeR. reflexivity. }
 split;[exact A|]. split;[exact B|].
 replace (i+6)%nat with (i+4+2)%nat by lia.
 rewrite <- (remT_re ka K) by (unfold j,expOK in *;lia).
 rewrite B,reOf_val. unfold childR. reflexivity.
Qed.
Lemma normalized_child ka i t :
 (3<=ka)%nat -> gates ka i t ->
 let j:=(2+t)%nat in let x:=remT ka i j in let w:=produced ka i t in
 childPsi15 ka (i+6) (S (S j)) w=outputPsi ka x /\
 childMass3 ka (i+6) (S (S j)) w=outputMass ka x.
Proof.
 intros K H j x w. destruct (three_rem _ _ _ K H) as (B & C & D).
 destruct H as (_ & (T & _) & U & _).
 pose proof (computed_gap _ _ _ K T U) as W. unfold cycleGap in W.
 fold j w x in W,B,C,D. rewrite B,C in W.
 unfold childPsi15,childMass3,psiIn,gainM. rewrite W,D.
 split;[reflexivity|]. unfold outputMass,deltaIn,childWidth. rewrite (Z.sub_sub_distr _ (AvK ka*childR ka x+PEK ka)). reflexivity.
Qed.
End lin3e224_balance.

Module lin3e224_class.
Import Individual62 ES_v3 List Arith Lia NArith ZArith Bool lin3e92_crossz lin3e83_law lin3e94_reg lin3e37_lean lin3e92_inv lin3e9_inv lin3e33_lean
 lin3e38_cyc lin3e35_hcr lin3e223_cycle lin3e38_k2 lin3e32_scal lin3e224_balance Znumtheory Zpow_facts lin3e18_geo lin3e27_geo ListNotations.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition balanced ka x := upperBalance ka x (T4 (crK ka) x).
Definition magnify ka := 267911425*(267911425+255*267911425*upperSlope ka).
Lemma step_delta c x : T4 c x - x=267911425*vv c x.
Proof. unfold T4. rewrite !reOf_val. unfold vv. ring. Qed.
Lemma cycle_shift ka i t :
 (3<=ka)%nat -> gates ka i t ->
 remT ka (i+8) (2+S (S t))=T4 (crK ka) (remT ka i (2+t)).
Proof.
 intros K ((_ & V & _) & _).
 replace (2+t)%nat with (S t+1)%nat by lia.
 replace (2+S (S t))%nat with (S t+3)%nat by lia.
 symmetry. apply (T4_C ka K);[lia|unfold valOKh,expOK in *;lia].
Qed.
Lemma factor_balance ka x :
 vL lam2 (kap2K ka) (balanced ka x)=magnify ka*vv (crK ka) x.
Proof.
 unfold vL. rewrite Z.add_comm, Z.mul_comm.
 pose proof (kap2_form (crK ka) (KKv ka) (UKKv ka) (OGK ka) (PEK ka)
   (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka)
   (balanced ka x)) as H.
 fold (kap2K ka) in H. rewrite Z.mul_comm. rewrite H.
 unfold balanced,upperBalance,upperBase,magnify. rewrite step_delta.
 unfold vv. generalize (CONK ka),(crK ka),(upperSlope ka). intros C c a. ring.
Qed.
Definition largeExp ka i t := 2*Z.of_nat (ka+5)+2<=4*Z.of_nat i-6-8*Z.of_nat t.
Lemma upper_class ka i t :
 (3<=ka)%nat -> largeExp ka i t ->
 balanced ka (remT ka i (2+t)) mod mZ (ka+5)=c2K ka.
Proof.
 intros K E. unfold largeExp in E.
 pose proof (factor_balance ka (remT ka i (2+t))) as B.
 rewrite (vv_tok ka K) in B by (unfold expOK;lia).
 pose proof (hres2_K ka K) as R.
 assert (P:0<mZ (ka+5)) by apply mZ_pos.
 apply Z.mod_divide in R;[|lia].
 apply div_mod_eq;[exact P| |unfold c2K;apply Z.mod_mod;lia].
 apply (Gauss _ (lam2-1)).
 2:{ unfold mZ. apply rel_prime_sym. apply rel_prime_Zpower_r;[lia|].
     apply Zgcd_1_rel_prime. reflexivity. }
 rewrite Z.mul_sub_distr_l.
 replace ((lam2-1)*balanced ka (remT ka i (2+t))-(lam2-1)*c2K ka)
   with (vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t)))-
    (kap2K ka+(lam2-1)*c2K ka)) by (unfold vL;lia).
 rewrite B. apply Z.divide_sub_r;[|exact R].
 apply Z.divide_mul_r. apply Z.divide_mul_l. apply Z.divide_mul_r.
 unfold Yq. rewrite p2_pow. apply Z.divide_mul_r. apply mZ_div2. lia.
Qed.
End lin3e224_class.

Module lin3e224_margin.
Import Individual62 ES_v3 List Arith Lia NArith ZArith Bool lin3e35_kap lin3e89_tokj lin3e92_crossz lin3e83_law lin3e94_reg lin3e92_inv lin3e35_hcr
 lin3e221_next lin3e38_sz lin3e223_cycle Znumtheory Zpow_facts lin3e18_geo ListNotations.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
Lemma far_index ka i j n :
 (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 vv (crK ka) (remT ka (i+2*n) j)=256^Z.of_nat n*vv (crK ka) (remT ka i j).
Proof.
 intros K J E. induction n as [|n IH].
 - rewrite Nat.add_0_r. change (256^Z.of_nat 0) with 1. ring.
 - replace (i+2*S n)%nat with (i+2*n+2)%nat by lia.
   rewrite <- (remT_f ka K) by (unfold expOK in *;lia).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc,<-IH.
   unfold vv. ring.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
Definition margin ka i t := smallIndex ka (i+20) (2+t).
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
Theorem tiny_input ka i t :
 (3<=ka)%nat -> gates ka i t -> margin ka i t ->
 let v:=vv (crK ka) (remT ka i (2+t)) in
 1<=v /\ 100000000000000000000*v<=4^Z.of_nat (PK ka).
Proof.
 intros K ((A & H & _) & _) M v.
 assert (E:expOK i (2+t)) by (unfold expOK,valOKh in *;lia).
 pose proof (Yq_pos ka K i (2+t) ltac:(lia) E) as Z0.
 pose proof (Bq_pos ka) as B.
 split.
 - unfold v. rewrite (vv_tok ka K i (2+t) ltac:(lia) E).
   pose proof (Z.mul_pos_pos (17*Yq ka i (2+t)) (5*Bq ka-1) ltac:(lia) ltac:(lia)). lia.
 - assert (F:expOK (i+20) (2+t)) by (unfold expOK in *;lia).
   pose proof (cap_exp ka K (i+20) (2+t) ltac:(lia) F M) as C.
   destruct (remT_range ka K (i+20) (2+t) ltac:(lia) F C) as (_ & T & _).
   pose proof (regP ka K) as R. rewrite (AP_R _ R) in T.
   pose proof (L_A _ R) as L.
   pose proof (far_index ka i (2+t) 10 K ltac:(lia) E) as D.
   change (256^Z.of_nat 10) with 1208925819614629174706176 in D.
   change (2*10)%nat with 20%nat in D. fold v in D.
   pose proof (far_index ka i (2+t) 9 K ltac:(lia) E) as D9.
   change (2*9)%nat with 18%nat in D9. fold v in D9.
   pose proof (remT_f ka K (i+18) (2+t) ltac:(lia) ltac:(unfold expOK in *;lia)) as G.
   replace (i+18+2)%nat with (i+20)%nat in G by lia.
   destruct A as (_ & A). destruct (remT_range ka K i (2+t) ltac:(lia) E A) as (J & _).
   pose proof (hcr0_K ka K) as C0.
   assert (J9:0<=remT ka (i+18) (2+t)).
   { change (256^Z.of_nat 9) with 4722366482869645213696 in D9.
     unfold v,vv in D9. clear - D9 J C0. lia. }
   unfold vv in D. clear - G J9 T L D. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL.
End lin3e224_margin.

Module lin3e224_guard.
Import lin3e213_train lin3e35_kap lin3e20_zone lin3e92_inv lin3e9_inv lin3e38_l1c lin3e35_hcr lin3e38_sz lin3e223_place lin3e223_cycle lin3e38_k2
 lin3e224_balance Znumtheory Zpow_facts lin3e27_geo lin3e38_fin lin3e12_unit2 lin3e224_class lin3e224_bounds lin3e224_margin lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma compact_con ka : (3<=ka)%nat ->
 4+CONK ka=18*Z.of_nat (PK ka)+17-64*4^Z.of_nat (PK ka).
Proof.
 intro K. pose proof (CON_K ka K) as C.
 assert (D:4^Z.of_nat (S (2*PK ka+4))=4*4^Z.of_nat (S (2*PK ka+3))).
 { replace (2*PK ka+4)%nat with (S (2*PK ka+3)) by lia. rewrite <- !p4_eq. apply fourS. }
 rewrite D in C. rewrite <- (p4_eq (S (PK ka))), fourS, p4_eq in C. lia.
Qed.
Lemma raised_power ka :
 4^Z.of_nat (upperP ka)=65536*(4^Z.of_nat (PK ka))^4.
Proof.
 unfold upperP,Pnx. replace (Z.of_nat (4*PK ka+8)) with (8+Z.of_nat (PK ka)*4) by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
Definition upperOK ka r :=
 r mod mZ (ka+5)=c2K ka /\ lo2K ka<=r /\
 0<=D02K ka+4*r<=4^Z.of_nat (upperP ka) /\ 0<=vL lam2 (kap2K ka) r.
Theorem upper_guard ka i t :
 (3<=ka)%nat -> gates ka i t -> margin ka i t -> largeExp ka i t ->
 upperOK ka (balanced ka (remT ka i (2+t))).
Proof.
 intros K H M E. split;[exact (upper_class ka i t K E)|].
 destruct (tiny_input ka i t K H M) as (V & Y).
 destruct H as (((_ & A) & G & _) & _).
 destruct (remT_range ka K i (2+t) ltac:(lia) ltac:(unfold valOKh,expOK in *;lia) A) as (X & _).
 pose proof (hcr0_K ka K) as C.
 pose proof (regP ka K) as R. pose proof (A_big _ R) as L.
 pose proof (n_A _ R) as D.
 pose proof (slope_bound _ L) as S0'. rewrite <- (FF_A ka K) in S0'.
 fold (upperSlope ka) in S0'.
 pose proof (balance_bound _ (Z.of_nat (PK ka)) (remT ka i (2+t)) (crK ka) (upperSlope ka) L ltac:(lia) ltac:(lia)
    ltac:(lia) C V Y S0') as B.
 assert (P:0<=vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t)))).
 { rewrite factor_balance. apply Z.mul_nonneg_nonneg;[|lia].
   unfold magnify. assert (0<=upperSlope ka) by (clear - L S0';nia). lia. }
 split;[|split;[|exact P]];clear P;
 unfold balanced,upperBalance,upperBase;rewrite step_delta,(compact_con ka K);
 unfold lo2K,D02K,RloN2;try rewrite raised_power;unfold Pnx;clear - B;lia.
Qed.
End lin3e224_guard.

Module lin3e224_cross.
Import lin3e17_val lin3t_round lin3b1_jump lin3r19_jump lin3e20_zone lin3e212_merge lin3e27_merge lin3e20_asc lin3e9_unit lin3e223_place lin3e38_k2
 Znumtheory Zpow_facts lin3e38_fin lin3e224_guard lin3e32_lv2 lin3e12_inv2 lin3e17_valb.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition bigSix ka := (6*lin3e0_fastphi.LpF (upperP ka))%N.
Definition qHigh ka := (2*S (upperP ka)+2)%nat.
Definition highPaid ka d rho m :=
 let P:=upperP ka in
 (rho<LpN (qHigh ka))%N /\
 Z.of_N (demand P rho)=lin3e212_merge.debit P d /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*d+OGc (S P) (KR P) true.
Theorem high_cross ka h k c s n G :
 (3<=ka)%nat -> (s<=2*LpN (S (upperP ka)))%N ->
 let d:=Z.of_N G-Z.of_N (bOf (S (upperP ka)) s) in
 lo2K ka<=d -> 0<=D02K ka+4*d<=4^Z.of_nat (upperP ka) -> d mod lin3e9_inv.mZ h=c ->
 Wok2 (upperP ka) h c=true -> lin3e28_merge.mwin false (upperP ka) k h (Z.to_N ((D02K ka+4*c) mod 4^Z.of_nat (S (S h))))=true ->
 let P:=upperP ka in let L:=bigSix ka in
 exists s1 n1 rho m,
 Crosses P s n G [L] [bigToken s n] s1 n1 (L-100) /\
 mergeB (S P) s1 n1 (L-100) (dtsN P)=Some (qHigh ka,rho,m) /\
 highPaid ka d rho m.
Proof.
 intros K T d B Band C Wo Win P L.
 pose proof (lvk2_K ka K) as H. fold (upperP ka) in H. fold P in H.
 destruct H as (S0' & L2 & _ & Lo & Range & Gap & D & _ & Hb & _ & _ & _ & _ & _ & HH).
 assert (V:lo2K ka<=d<=M2K ka).
 { split;[exact B|]. unfold M2K. apply Z.div_le_lower_bound;[lia|].
   clear - Band. unfold D02K,upperP in Band. lia. }
 assert (Cross:CrossZ2 P d [L]).
 { cbn [CrossZ2]. assert (Pos:0<=d) by (clear - Lo B;lia). split;[exact Pos|]. split.
   - apply Wok2_land with (h:=h) (c:=c);[exact Wo| |].
     + rewrite Z2N.id by exact Pos. exact C.
     + rewrite Z2N.id by exact Pos. exact (Range _ V).
   - exact (conj HH I). }
 destruct (lin3e40_cross.mergeU_core lin3e15_inst.ucfz (proj1 lin3e40_lvg.ClsOb_cfz) (proj1 (proj2 lin3e40_lvg.ClsOb_cfz)) (proj2 (proj2 lin3e40_lvg.ClsOb_cfz)) P S0' false k h c (KR P) (D02K ka)
   eq_refl D Win Hb [] s n G T (lin3e40_cross.CrossZ2_G _ _ _ Cross) Band C) as (Bs & s1 & n1 & rho & m & X & M & O & Y & Z0).
 change (map Z.of_N (rev Bs)=[Z.of_N (bigToken s n)]) in Z0.
 assert (Eq:Bs=[bigToken s n]).
 { apply (f_equal (map Z.to_N)) in Z0. rewrite map_map in Z0.
   replace (map (fun x => Z.to_N (Z.of_N x)) (rev Bs)) with (rev Bs) in Z0.
   2:{ symmetry. rewrite <- (map_id (rev Bs)) at 2. apply map_ext. intro x. apply N2Z.id. }
   cbn [map] in Z0. rewrite N2Z.id in Z0. apply (f_equal (@rev N)) in Z0.
   rewrite rev_involutive in Z0. exact Z0. }
 subst Bs. exists s1,n1,rho,m. split;[exact X|]. split;[exact M|].
 destruct (mergeB_ok (S P) s1 n1 _ _ _ rho m 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 split;[exact I|]. split;[|exact O].
 unfold demand,lin3e212_merge.debit. fold P.
 assert (Q:PEof P=(2*S P+2)%nat) by (clear;unfold PEof;lia).
 rewrite Q. rewrite (used_psi (FE (2*S P+2) tE) rho rho (or_introl eq_refl)
   ltac:(change (rho<=LpN (2*S P+2)-1)%N;clear - I;lia) (N.le_refl _)).
 rewrite N.sub_diag,Y. reflexivity.
Qed.
Theorem upper_cross ka s n G :
 (3<=ka)%nat -> (s<=2*LpN (S (upperP ka)))%N ->
 let d:=Z.of_N G-Z.of_N (bOf (S (upperP ka)) s) in
 upperOK ka d ->
 let P:=upperP ka in let L:=bigSix ka in
 exists s1 n1 rho m,
 Crosses P s n G [L] [bigToken s n] s1 n1 (L-100) /\
 mergeB (S P) s1 n1 (L-100) (dtsN P)=Some (qHigh ka,rho,m) /\
 highPaid ka d rho m.
Proof.
 intros K T d (C & B & Band & _). pose proof (lvk2_K ka K) as H. destruct H as (_ & _ & Wo & _ & _ & _ & _ & Win & _).
 exact (high_cross ka _ _ _ s n G K T B Band C Wo Win).
Qed.
End lin3e224_cross.

Module lin3e224_rear.
Import lin3e35_cst lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_unit lin3e220_merge
 lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e222_values lin3e222_pair
 lin3e16_turn lin3e223_place lin3e223_token lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_balance lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma exact_rear ka i t X : (3<=ka)%nat -> gates ka i t ->
 3*p4 (upperP ka)<=Z.of_N X ->
 let g:=cycleRear ka i t (lowerGap ka i t X) in
 Z.of_nat (afterChild ka g)=outputGap ka (remT ka i (2+t)) (Z.of_N X).
Proof.
 intros K H U g.
 destruct (three_rem _ _ _ K H) as (B & _).
 destruct H as ((E & _) & M & _).
 assert (Q:(S (sizeM ka)<=upperP ka)%nat).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (lower_room _ _ _ _ K E U) as (_ & L & _).
 destruct (ample_guard _ _ _ _ _ K M Q L) as (O & Y).
 destruct (gap_child ka (upperP ka) g K Q Y) as (_ & Z0 & _). rewrite Z0.
 set (W:=lowerGap ka i t X) in *.
 assert (W0:Z.of_nat W=Z.of_N X-2-4-KKv ka+4*remT ka i (2+t)-UKKv ka).
 { rewrite (KR_K ka K),(UK_K ka K). pose proof (compare_p4 1 (upperP ka) ltac:(unfold upperP,Pnx;lia)).
   change (4<=p4 (upperP ka)) in H. unfold W,lowerGap in L |- *. clear - L H. lia. }
 unfold overOK in O. change (signedM ka (i+2) (S (2+t)) W+Z.of_nat (cOv (sizeM ka))<=0) in O.
 assert (V:Z.of_nat g= -signedM ka (i+2) (S (2+t)) W-Z.of_nat (cOv (sizeM ka))).
 { unfold g,cycleRear,residueM,remain. clear - O. lia. }
 rewrite V. unfold signedM,billM,lin3e212_merge.debit. rewrite W0,B.
 change (PEof (PK ka)) with (sizeM ka). rewrite (proj2 (width_eq ka)).
 unfold outputGap. rewrite (cOvK_4 ka K),(cOvPE_K ka K). lia.
Qed.
Definition carryData ka i t s m :=
 childNumbers ka (i+6) (S (S (2+t))) (produced ka i t) s m.
Lemma carry_data ka i t s m :
 (3<=ka)%nat -> gates ka i t -> carryData ka i t s m ->
 let x:=remT ka i (2+t) in let X:=Z.of_N (bigToken s m) in
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x /\
 15*Z.of_N (bOf (above ka) s)=outputPsi ka x-15*psiO0K ka+15*uEcQK ka.
Proof.
 intros K H C x X.
 destruct (normalized_child _ _ _ K H) as (P & M).
 destruct H as (A & B & D & E).
 pose proof (next_test _ _ _ K A B D E) as O.
 destruct (upper_token _ _ _ _ _ _ K O C) as (L & V).
 rewrite P,M in V. split;[exact L|]. split;[exact V|].
 destruct C as (U & T & _). unfold x. rewrite (bOf_psi _ _ U),<-P,<-T.
 unfold above,childWidth. lia.
Qed.
Theorem countdown_balance ka i t j d s m u v :
 (3<=ka)%nat -> gates ka i t -> gates ka j d ->
 carryData ka i t s m -> carryData ka j d u v ->
 Z.of_nat (afterChild ka (newGap ka j d s m))-Z.of_N (bOf (above ka) u)=
 upperBalance ka (remT ka i (2+t)) (remT ka j (2+d)).
Proof.
 intros K H J A B.
 destruct (carry_data _ _ _ _ _ K H A) as (L & X & _).
 destruct (carry_data _ _ _ _ _ K J B) as (_ & _ & U).
 pose proof (affine_balance ka _ (remT ka j (2+d)) _ K X) as R.
 unfold newGap,upperReturn. rewrite (exact_rear _ _ _ _ K J L).
 clear - U R. lia.
Qed.
End lin3e224_rear.

Module lin3e227_upper.
Import lin3d25_window lin3e184_edge lin3e9_unit lin3e9_inv lin3e223_place lin3e224_guard lin3e224_cross lin3e38_fin lin3e34_tr lin3e27_inv lin3e27_geo
 lin3e38_up lin3e38_inv lin3e30_carry lin3e38_k2.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition UpInv ka := InvL (upperP ka) (ka+5) (c2K ka) lam2 (kap2K ka) (lo2K ka) (M2K ka).
Definition UpPre ka d st :=
 PreZ (upperP ka) (ka+5) (c2K ka) lam2 (kap2K ka) (lo2K ka) (M2K ka) d (Some st).
Definition zone ka st := lin3e38_up.zoneOf (upperP ka) (Some st) [].
Definition startL G : lst := ([],G,None,None).
Definition tollL P := lin3d25_window.UoN P+lin3s6_kd.KdC P.
Definition afterL ka d G : lst :=
 let P:=upperP ka in
 ([d],bigSix ka,Some (Z.to_N (gz G+4*d-KR P-tollL P)),None).
Lemma no_higher ka d st st' : (3<=ka)%nat -> UpPre ka d st ->
 (forall X:N, upP (upperP ka) lam2 (kap2K ka) (M2K ka)
  (fun _ _ _ => None) 0 0 0 (Z.of_N X) d (Some st) []=Some (X,st',[])) ->
 UpInv ka st' /\ forall X:N, AscV (upperP ka) (Z.of_N X) d (zone ka st) X (zone ka st').
Proof.
 intros K H U.
 assert (A:forall X:N, AscV (upperP ka) (Z.of_N X) d (zone ka st) X (zone ka st') /\ UpInv ka st').
 { intro X. destruct (upP_ok _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => None) 0 0 0
      (lvk2_K ka K) ltac:(intros;discriminate) _ _ _ _ _ _ _ (U X) H) as (T & V & _).
   exact (conj T V). }
 split;[exact (proj2 (A 0%N))|intro X;exact (proj1 (A X))].
Qed.
Theorem initial_upper ka d G : (3<=ka)%nat -> upperOK ka d ->
 B0of (upperP ka) (M2K ka)<=Z.of_N G ->
 UpInv ka (afterL ka d G) /\ forall X:N,
 AscV (upperP ka) (Z.of_N X) d (zone ka (startL G)) X (zone ka (afterL ka d G)).
Proof.
 intros K (C & B & Band & V) H.
 assert (L:d<=M2K ka).
 { unfold M2K. apply Z.div_le_lower_bound;[lia|].
   unfold D02K,upperP in Band. lia. }
 apply no_higher;[exact K| |].
 - split;[split;[apply TrGL_nil|exact H]|exact (conj C (conj B V))].
 - intro X.
   assert (A:lin3e38_up.capSb lam2 (kap2K ka) (M2K ka) d []=true).
   { unfold lin3e38_up.capSb. apply Z.leb_le.
     cbn [length Z.of_nat Z.pow]. unfold vL,lam2. lia. }
   unfold upP,upL,startL. rewrite A,N2Z.id. reflexivity.
Qed.
End lin3e227_upper.
