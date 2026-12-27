(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e208_to_e371_end e213_to_e220_choice e221_to_e613_wide
 e224_to_e483_uniform e227_to_e610_mature e229_to_e233_mark e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e27_to_e38_up
 e30_to_e40_chk e39_to_e365_tight e39_to_w08_pow e491_to_e706_join e499_to_e512_hit e522_to_e566_weight e84_to_zq_form e92_to_e509_factor.
From L3 Require lin3e558_action.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e536_block.
Import lin3e20_zone lin3e42_fast lin3e297_threshold lin3e227_upper lin3e525_tick lin3e306_gap lin3e306_descend lin3e212_cost lin3e212_merge
 lin3e536_flow lin3e41_tow lin3e34_tr lin3e214_end lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4 lin3e230_cost.thirdGap lin3e257_div.bill tollL.
Lemma budget_max d r rs : budgeted d r rs -> 0<=dM d.
Proof.
 intros [(_ & _ & _ & L & _) [_ [A B]]].
 destruct rs as [|x xs].
 - change (newL (dP d) r []) with [r] in B. inversion B as [|? ? [[U V] _] _]. lia.
 - inversion A as [|? ? [U V] _]. lia.
Qed.
Lemma gap_too_small C r M : RegA C -> narrowSeed C r -> 0<=M ->
 Z.of_N (Z.to_N (r-tollL C))<MRof C M+4.
Proof.
 intros R [H U] A. pose proof (lin3e297_threshold.merge_floor C M R A).
 replace (PEof C) with (4+(C+C))%nat in U by (unfold PEof;lia).
 rewrite p4plus in U. change (p4 4) with 256 in U. rewrite Z2N.id by lia. lia.
Qed.
Theorem no_upper_merge C r x z : RegA C -> narrowSeed C r ->
 ~Rise C x [([sixGap C],Some (Z.to_N (r-tollL C)),None)] z.
Proof.
 intros R H T. inversion T;subst.
 match goal with
 | A:budgeted ?d ?v ?rs, B:readyGap ?d _ |- _ =>
   pose proof (gap_too_small _ _ _ R H (budget_max d v rs A)) as L;
   destruct B as [_ [_ V]];exact (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ V L))
 end.
Qed.
Theorem merge_debt C r x : RegA C -> narrowSeed C r -> 0<=x ->
 let h:=left_gap C r in
 short_gap C r /\ 3*p4 (PEof C)<4*lin3e306_gap.deficit C x h.
Proof.
 intros R [H U] X h.
 pose proof (lin3e212_cost.merge_floor C R x X) as F. rewrite <-p4_eq in F.
 change (p4 (PEof C)<debit C x) in F.
 unfold short_gap,lin3e306_gap.deficit,h,left_gap. lia.
Qed.
End lin3e536_block.

Module lin3e560_gap.
Import lin3e229_hit lin3e230_cost lin3e288_reserve lin3e42_fast lin3e525_tick lin3e213_train lin3e299_loose lin3e20_zone lin3e274_return
 lin3e521_scale lin3e508_dist lin3e536_flow lin3e534_rise lin3e297_threshold lin3e297_interval lin3e297_saved lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Transparent lin3e257_exit.exitR.
Definition strongPrice z y := p4 (S z)<=Z.of_nat y<=80*p4 z.
Lemma narrow_return P z y a b x g :
 let C:=Pnx P in let gf:=save P (N.of_nat (y-2)) a b in
 RegA P -> spacing C z -> (S C+2<=z)%nat -> strongPrice z y ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 p4 (S C)<=2*thirdGap P gf /\ narrowSeed C (further P x g gf).
Proof.
 intros C gf R [_ [S0 _]] L [Y B] A U D T H V.
 pose proof (paid_large (S C) z (Z.of_nat y) L Y) as W. rewrite Nat2Z.id in W.
 pose proof (lin3e297_saved.saved_bounds P (N.of_nat (y-2)) a b R A D T) as M.
 fold gf in M. rewrite p4plus in M.
 pose proof (lin3e274_return.next_scale P) as E. fold C in E.
 pose proof (bill_interval _ _ _ R H V) as F. fold C in F.
 pose proof (toll_room C (proj2 (proj2 R))) as J.
 pose proof (proj2 (costs_positive C (proj2 (proj2 R)))) as K.
 pose proof (quad_le _ _ S0) as O. rewrite p4plus in O. change (p4 5) with 1024 in O.
 pose proof (quad_le P z ltac:(unfold C,Pnx in L;lia)) as I.
 rewrite <-p4_eq in U. pose proof (four_pos (S C)). pose proof (four_pos z).
 unfold further,narrowSeed. lia.
Qed.
End lin3e560_gap.

Module lin3e560_reward.
Import lin3e41_tow lin3e42_fast lin3e521_scale lin3e539_limit lin3e306_gap lin3e214_end lin3e537_cross lin3e371_end lin3e537_contact lin3e213_contact
 lin3e38_lvk lin3e372_price lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e230_cost.thirdGap lin3e257_div.token
 lin3e257_div.bill lin3e227_upper.tollL.
Local Transparent lin3e257_exit.exitR.
Lemma contact_floor q p D B :
 (10<=p)%nat -> (p+5<=q<=2*p)%nat -> ( 2*D<3*p4 q ->
 p4 (S (endHeight q p))<=endToken q p D B)%Z.
Proof.
 intros L H U.
 pose proof (base_range q).
 pose proof (lin3e214_end.upper q p D ltac:(lia) ltac:(unfold value;lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as T. rewrite <-p4_eq in T.
 unfold endToken,endValue,dvValue,endHeight. lia.
Qed.
Theorem contact_price f p x v :
 let C:=dP f in let e:=dbHeight C p in
 RegA C -> spacing C p -> loneAdmission f x -> short_gap C v ->
 p4 (S e)<=reward C p x v<=16*p4 e.
Proof.
 intros C e R W A H.
 destruct (exact_gap _ _ H) as [J T].
 destruct (lone_band _ _ _ R A T) as [D U].
 destruct (proj2 (lone_range f x A)) as [B M].
 unfold e,dbHeight,reward. destruct W as [L E].
 split.
 - exact (contact_floor _ _ _ _ L E U).
 - apply end_limit;[exact L|exact E|exact D|].
   exact (point_bound C x _ R B M D).
Qed.
End lin3e560_reward.

Module lin3e560_touch.
Import lin3e41_tow lin3e42_fast lin3e525_tick lin3e540_cross lin3e299_loose lin3e520_gaps lin3e521_scale lin3e539_limit lin3e558_action lin3e536_flow
 lin3e536_block lin3e537_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e230_cost.thirdGap lin3e257_div.token
 lin3e257_div.bill lin3e227_upper.tollL.
Local Transparent lin3e257_exit.exitR.
Definition paidContact C p x v := lin3e520_gaps.fresh (Z.to_nat (reward C p x v)).
Theorem narrow_contact d p x v :
 let C:=dP d in RegA C -> spacing C p -> loneAdmission d x -> narrowSeed C v ->
 (forall w,~Rise C x [loose C v] w) /\
 actionAt C x false p [loose C v] true (dbHeight C p) (paidContact C p x v).
Proof.
 intros C R S0 A N. split.
 - intros w. exact (no_upper_merge C v x w R N).
 - pose proof (proj1 (merge_debt C v x R N (proj1 (proj2 (lone_range d x A))))) as L.
   exact (turnContact C x [] [] C x v p (lin3e540_cross.touch d x v R A L) S0).
Qed.
End lin3e560_touch.

Module lin3e560_bank.
Import lin3e41_tow lin3e42_fast lin3e525_tick lin3e213_train lin3e288_class lin3e299_loose lin3e520_gaps lin3e34_tr lin3e558_quiet lin3e521_scale
 lin3e539_limit lin3e227_room lin3e558_action lin3e536_flow lin3e536_block lin3e214_end lin3e537_cross lin3e560_gap lin3e560_touch lin3e216_room
 lin3e560_reward lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e230_cost.thirdGap lin3e257_div.token
 lin3e257_div.bill lin3e227_upper.tollL.
Local Transparent lin3e257_exit.exitR.
Lemma fresh_stock P M y e :
 RegA P -> (4*M<=4^Z.of_nat P)%Z -> 2*P+7<=e ->
 (p4 (S e)<=Z.of_nat y)%Z ->
 stocked P M (lin3e520_gaps.fresh y).
Proof.
 intros R A E Y.
 change (B0of P M<=Z.of_N (N.of_nat (y-2)))%Z.
 apply large_B0;[exact R|exact A|].
 pose proof (compare_p4 (P+P+7) (S e) ltac:(lia)) as D.
 rewrite !p4plus in D. change (p4 7) with 16384%Z in D.
 pose proof (four_pos P). nia.
Qed.
Theorem contact_stock d p x v :
 let C:=dP d in let e:=dbHeight C p in
 RegA C -> spacing C p -> loneAdmission d x -> narrowSeed C v ->
 (forall w,~Rise C x [loose C v] w) /\
 actionAt C x false p [loose C v] true e (paidContact C p x v) /\
 stocked C (dM d) (paidContact C p x v) /\
 strongPrice e (Z.to_nat (reward C p x v)).
Proof.
 intros C e R S0 A N.
 destruct (narrow_contact d p x v R S0 A N) as [F B].
 pose proof (proj1 (merge_debt C v x R N (proj1 (proj2 (lone_range d x A))))) as L.
 destruct (contact_price d p x v R S0 A L) as [Low Hi]. fold C e in Low,Hi.
 assert (Y:strongPrice e (Z.to_nat (reward C p x v))).
 { unfold strongPrice. pose proof (four_pos e). pose proof (four_pos (S e)).
   rewrite Z2Nat.id by lia. lia. }
 split;[exact F|]. split;[exact B|]. split;[|exact Y].
 exact (fresh_stock C (dM d) _ e R (max_width d (proj1 (proj1 A)))
   (proj1 (proj1 (db_scale _ _ S0))) (proj1 Y)).
Qed.
End lin3e560_bank.

Module lin3e564_small.
Import lin3e230_cost lin3e288_reserve lin3e42_fast lin3e213_train lin3e20_zone lin3e508_dist lin3e214_end lin3e297_saved lin3e560_gap lin3e371_end
 lin3e521_scale lin3e233_mark lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K thirdGap lin3e257_div.token lin3e257_div.bill
 lin3e227_upper.tollL.
Local Transparent lin3e257_exit.exitR.
Lemma short_fit P p :
 spacing P p -> scales3 (S (Pnx P)) (dbHeight P p-2).
Proof. unfold spacing,scales3,dbHeight,endHeight,PEof,Pnx. lia. Qed.
Lemma low_contact P p y a b :
 let q:=S (Pnx P) in let A:=thirdGap P (save P (N.of_nat (y-2)) a b) in
 RegA P -> spacing P p -> strongPrice (dbHeight P p) y ->
 (0<=a<=4^Z.of_nat P)%Z -> (0<=b /\ 4*b<=4^Z.of_nat P)%Z ->
 (0<=A /\ 2*A<p4 q)%Z.
Proof.
 intros q A R S0 [Y U] [L D] [B E].
 destruct (proj1 (db_scale P p S0)) as [H T].
 pose proof (lin3e297_saved.saved_bounds P (N.of_nat (y-2)) a b R L B E) as M.
 fold A in M.
 pose proof (quad_le (P+P+7) (S (dbHeight P p)) ltac:(lia)) as X.
 rewrite p4plus in X. change (p4 7) with 16384%Z in X.
 pose proof (quad_le P (dbHeight P p) ltac:(lia)) as W. rewrite <-p4_eq in D.
 pose proof (quad_le (dbHeight P p+4) q ltac:(unfold q;lia)) as Q.
 rewrite p4plus in Q. change (p4 4) with 256%Z in Q.
 pose proof (four_pos (P+P)). pose proof (four_pos (dbHeight P p)). lia.
Qed.
End lin3e564_small.
