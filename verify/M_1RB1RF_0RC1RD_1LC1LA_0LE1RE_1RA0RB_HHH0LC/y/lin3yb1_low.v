(* lin3yb1_low (stage lin3yb1, by hand): THE LOW ROOT OF REMAINDER 3 OF THE LINE FROM ITS OWN NUMBERS.
   merge_all : at an odd first root date over the limit the visit merges for every contact x >= 0 with 15 A <= 352 X, A = 4x + 12P + 16 (low, middle and high zone: the middle one by lin3x05_good.first_good, the high one by lin3exk_carry.retry_at_merges).
   low_own   : C = 4m+15 and 2 rootX <= 11 X give lin3ya7_third.lowThird N m.  No toll is asked, no level, no step bound. *)
From L3 Require lin3x05_good lin3exk_carry lin3xf3_num lin3xf3_root lin3xb1_scan lin3ya7_third lin3yb1_own lin3yb1_root lin3h15_e504_class lin3h70_root lin3h68_root lin3e669_align lin3v12_mid lin3e772_bounds lin3e772_index lin3e773_lower lin3e774_residue lin3e259_index lin3e573_order lin3h15_e504_hist lin3h15_e505_pay lin3h17_e546_gate lin3x03_mid lin3xv6_kind lin3w11_rows lin3h78_wide lin3e38_lvl lin3h92_meter lin3w22_mid.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e40_w4 lin3e9_inv lin3e41_tow lin3e221_loop lin3e223_place lin3e257_measured.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation chargeAt := lin3e772_index.chargeAt.
Lemma small_size k : 7<=k -> (100*(12*Z.of_nat (upperP k)+16)<=4^Z.of_nat (upperP k))%Z.
Proof.
 intro K. pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as B. change (lin3e38_lvl.PL k 1) with (upperP k) in B. revert B. generalize (upperP k). intros P B0. assert (B:976<=P) by lia. clear B0 K. induction B as [|j H IH];[apply Z.leb_le;vm_compute;reflexivity|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem merge_all k C : let x:=valueAt (lowD k 3) (@lin3h15_e504_hist.due true k 0) C (markerAt 2 C) in
 7<=k -> lin3h68_root.firstOverL true k C -> C mod 2=1 -> (15*chargeAt (upperP k) x<=352*4^Z.of_nat (upperP k))%Z -> lin3xb1_scan.mergePriceL true k C.
Proof.
 intros x K F Odd Hi. set (d:=lowD k 3) in *. destruct (lin3h70_root.bottom_readyL true k K) as [V _]. pose proof V as (D & Reg & _ & _). fold d in D,Reg.
 pose proof (lin3h70_root.bottom_ageL true k C K F) as Age.
 assert (MC:markerAt 2 C<=C /\ C<=2*markerAt 2 C /\ 2*markerAt 2 C<=C+1).
 { unfold lin3e259_index.markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(discriminate)) as X. pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(discriminate)) as Z.
   pose proof (Nat.div_mod C 2 ltac:(discriminate)) as Y. clear - X Y Z Odd. lia. }
 pose proof (lin3e669_align.floor_value _ _ C (markerAt 2 C) V (proj1 MC)) as X. pose proof (proj1 V) as (_ & _ & _ & LO & _). fold d in X,LO.
 assert (X0:(0<=x)%Z) by (unfold x;clear - X LO;lia).
 assert (Dg:(x mod mZ (dh d)=dc d)%Z).
 { unfold x,d. rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true k (S C) (markerAt 2 C) ltac:(clear - K;lia) ltac:(clear - MC;lia)) ltac:(clear - MC Age;lia)). }
 change (upperP k) with (dP d) in Hi. pose proof (small_size k K) as Sm. change (upperP k) with (dP d) in Sm.
 split;[exact Odd|]. fold d x. split.
 - destruct (Z_le_gt_dec (15*chargeAt (dP d) x) (112*4^Z.of_nat (dP d))) as [L|L].
   + apply (lin3exk_carry.retry_at_merges d x D Reg Dg). split;[exact X0|]. left. exact L.
   + destruct (Z_lt_le_dec (chargeAt (dP d) x) (8*4^Z.of_nat (dP d)+3*Z.of_nat (dP d)+12)) as [H|H].
     * assert (Mi:lin3e774_residue.middle (dP d) x) by (split;[exact (Z.gt_lt _ _ L)|exact H]).
       exact (lin3v12_mid.middle_at d x D Reg Mi (lin3x05_good.first_good k x ltac:(lia) Dg Mi)).
     * apply (lin3exk_carry.retry_at_merges d x D Reg Dg). split;[exact X0|]. right. split;[exact H|exact Hi].
 - pose proof (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL k 1 ltac:(lia))) as Ap. change (lin3e38_lvl.PL k 1) with (dP d) in Ap. rewrite Ap.
   unfold lin3e772_index.chargeAt in Hi. clear - Hi Sm. lia.
Qed.
Theorem low_own N m : 7<=level N -> lin3yb1_own.rootC (level N)=4*m+15 -> S (lin3yb1_own.rootC (level N))<lin3h92_meter.lastTurnL (level N) ->
 (2*lin3yb1_root.rootX (level N)<=11*4^Z.of_nat (upperP (level N)))%Z -> lin3ya7_third.lowThird N m.
Proof.
 intros K EC Late Hi. set (k:=level N) in *. pose proof (lin3yb1_own.own_over k K) as F. assert (Ec:lin3yb1_own.rootC k=lin3x03_mid.cutDate m 3) by (unfold lin3x03_mid.cutDate;lia).
 unfold lin3yb1_root.rootX in Hi. rewrite Ec in *. assert (Odd:lin3x03_mid.cutDate m 3 mod 2=1) by (replace (lin3x03_mid.cutDate m 3) with (1+(2*m+7)*2) by (unfold lin3x03_mid.cutDate;lia);rewrite Nat.Div0.mod_add;reflexivity).
 pose proof (small_size k K) as Sm.
 pose proof (merge_all k (lin3x03_mid.cutDate m 3)) as Pr. cbv zeta in Pr. specialize (Pr K F Odd ltac:(unfold lin3e772_index.chargeAt;clear - Hi Sm;lia)).
 pose proof (lin3xf3_root.third_price N m K) as Px. rewrite (lin3xf3_num.Dt m) in Px. fold k in Px.
 destruct (lin3xf3_root.third_mark m) as [Mk _]. rewrite (lin3xf3_num.Dt m) in Mk. rewrite Mk,Px in Hi.
 assert (X0:(0<=@lin3h15_e505_pay.exitPay true k (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2))))%Z).
 { rewrite <-Px. destruct (lin3h70_root.bottom_readyL true k K) as (Vi & _).
   refine (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 Vi))))) (lin3e669_align.floor_value _ _ (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2))) Vi _)). unfold lin3x03_mid.cutDate. clear. lia. }
 split;[|exact (conj X0 Hi)]. destruct F as (Lim & Over). split;[exact Lim|]. split;[exact Over|]. split;[exact Pr|]. split;[|exact Late].
 fold k. set (x:=@lin3h15_e505_pay.exitPay true k (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))) in *.
 assert (P0:(0<=12*Z.of_nat (upperP k))%Z) by lia. set (X:=(4^Z.of_nat (upperP k))%Z) in *. assert (B:(1600<=X)%Z) by lia.
 assert (Y:(1024*x+264<=5888*X)%Z) by lia. pose proof (Z.mul_le_mono_nonneg_l _ _ X ltac:(lia) Y) as W.
 replace (X*(1024*x+264))%Z with (1024*X*x+264*X)%Z in W by ring. replace (X*(5888*X))%Z with (5888*(X*X))%Z in W by ring. replace (5888*X*X)%Z with (5888*(X*X))%Z by ring. lia.
Qed.
