(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e111_conv_to_int e112_to_e216_room e122_to_i44_rear e126_to_e402_gate
 e131_to_f79_base e134_to_i06_rear e15_to_e17_bval e17_to_e54_endl e20_to_xh4_ser e210_to_e690_price e221_to_e308_gate e331_to_e709_stage e35_to_e702_origin
 e37_to_e127_toti e450_to_xw2_fold e478_to_e478_gen e702_to_xd9_head e708_to_v21_tight e741_to_v07_marg e772_bounds_to_bounds e774_to_e775_base
 e774_to_xu9_res e77_to_e98_inst e9_to_e16_pi f01_to_xw2_walk f10_to_f10_stage r_to_t_count v07_to_xw2_touch w58_to_xw2_room.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xv3_price.
(* The only large payment is at the original height with no marker dropped. *)
Import lin3e775_seed lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e17_abs lin3e17_val lin3d27_death lin3e35_cst lin3e38_sz
 lin3e774_residue lin3e775_clock lin3e775_bill lin3e775_walk lin3xu2_seed lin3xu9_mark lin3e35_kap lin3xu2_core lin3e17_law lin3e775_law.
Local Notation scale := lin3e774_residue.scale.
(* Either the scale lost a factor of four, or the last marker
   made the starting price at least -2 X. Both give the same bound. *)
Lemma small_or_top P x j ws q n T v :
 (j<=P)%nat -> onStrip P j x -> fallsTo P j x ws q n T v -> -T<=8*scale P ->
 -(scale n*T)<=2*(scale P*scale P) \/
 (j=0%nat /\ n=P /\ q=P /\ T=lowStart P x).
Proof.
 intros J [_ Slope] (_ & _ & _ & N & Sum & _ & Eq) T8.
 pose proof (scale_pos n) as Np. pose proof (scale_pos P) as Xp.
 destruct (Nat.eq_dec n P) as [->|L].
 - pose proof (Eq eq_refl) as A.
   destruct j as [|i];[right;cbn [raise] in A;repeat split;lia|left].
   rewrite (raise_last (S i) P),Z.add_assoc in Slope by lia.
   replace (S (P-S i)) with (P-i)%nat in Slope by lia.
   pose proof (scale_mono (P-i) P ltac:(lia)).
   rewrite <-Z.mul_opp_r. replace (2*(scale P*scale P)) with (scale P*(2*scale P)) by ring.
   apply Z.mul_le_mono_nonneg_l;lia.
 - left. pose proof (scale_mono (S n) P ltac:(lia)) as M. rewrite scaleS in M.
   assert (A:scale n*(-T)<=scale n*(8*scale P)) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (B:4*scale n*(2*scale P)<=scale P*(2*scale P)) by (apply Z.mul_le_mono_nonneg_r;lia).
   rewrite Z.mul_opp_r in A. lia.
Qed.
End lin3xv3_price.

Module lin3ya5_price.
(* The shorter child's word paid from one side, for any gap w behind the merge.  X = 4^PK.
   The register reads the frozen word from K1 (b = true, need bneedG) or from KE (b = false, need bnE, four times as much).
   billB      : the exact bill of side b:  E + 8 L + 12 + 4^P0K <= w.
   payB_of_bill : that bill pays side b.
   drop_walk moves from the shorter child to a walk with j+1 markers.
   bill_budget bounds both sides with the same linear function of the final price. *)
Import lin3e772_index lin3e775_seed lin3xu2_fall lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e17_abs
 lin3e17_val lin3e17_ret lin3e20_asc lin3d27_death lin3e35_cst lin3e38_sz lin3e774_residue lin3e775_clock lin3e775_bill lin3e775_walk lin3xu2_seed
 lin3xu9_mark lin3e223_place lin3e35_kap lin3xv3_num lin3xv3_price lin3xu9_price lin3xu2_core lin3e17_law lin3e775_law.
Local Notation scale := lin3e774_residue.scale.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation p4_eq := lin3e93_sweep.p4_eq.
(* Both sides pay the same bill with their own value of needB. *)
Definition wordPriceB ka b p (rest:nat) : Prop :=
 let d:=lin3xw2_room.needB b p in let g:=N.of_nat rest in
 (d<=g)%N /\ p4 (P0K ka)<=Z.of_N (g-d)<=64*p4 (upperP ka) /\ lin3e105_skel.rN (g-d)=3%nat.
Definition billB ka (b:bool) q n T (w:nat) : Prop := let p:=(q+n+2)%nat in
 shortE n T+8*Z.of_N (LpN (if b then p-1 else p)%nat)+12+p4 (P0K ka)<=Z.of_nat w.
Theorem payB_of_bill ka b q n T w : let p:=(q+n+2)%nat in
 T<=0 -> billB ka b q n T w -> Z.of_nat w<=40*p4 (upperP ka) -> Z.of_nat w mod 4=3 ->
 shortCost q n T<=Z.of_nat w-4 /\ wordPriceB ka b p (Z.to_nat (Z.of_nat w-4-shortCost q n T)).
Proof.
 intros p T0 Bl W W4. unfold billB in Bl. cbv zeta in Bl. fold p in Bl.
 destruct (paid_gap b q n T (Z.of_nat w) (p4 (P0K ka)) (64*p4 (upperP ka))
            T0 ltac:(rewrite p4_eq;apply Z.pow_nonneg;lia) Bl ltac:(lia)) as (Paid & Fit & Range & Mod).
 split;[exact (proj2 Paid)|]. unfold wordPriceB.
 replace (N.of_nat (Z.to_nat (Z.of_nat w-4-shortCost q n T))) with (Z.to_N (Z.of_nat w-4-shortCost q n T)) by lia.
 rewrite W4 in Mod. apply (Nat2Z.inj _ 3) in Mod.
 exact (conj Fit (conj Range Mod)).
Qed.
Theorem drop_walk (Price:nat->nat->Prop) ka start j ws q n T v w (R:list run) : let P:=PK ka in let Y:=p4 (upperP ka) in
 (j<=P)%nat -> q=(P-j+(P-n))%nat -> (1<=n<=P)%nat -> (P<=2*n+3)%nat -> T<=-1 -> -T<=8*scale P -> T mod 4=0 -> 6<=v ->
 4096*(scale P*scale P)<=Y -> Z.of_nat P<=scale P -> 1000000<=scale P -> (4100<=w)%nat ->
 (shortCost q n T<=Z.of_nat w-4 /\ Price (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T))) ->
 childOf start ws q n T v ->
 exists g p rest Rt,(p+j=2*P+2)%nat /\ p4 (P0K ka)<=Z.of_N g<=64*Y /\ lin3e105_skel.rN g=O /\
  den Rt 0inf=WOv (S p) *> [S0]^^rest *> den R 0inf /\ Price p rest /\
  forall l,start l (Dd *> [S0]^^w *> den R 0inf) -[tm]->+ Walk l (Z.to_N v::leftOf ws) (g+2)%N Rt.
Proof.
 intros P Y J Q N Nl T0 T8 Tm V6 Up PX XB W41 Pay (i & m & Bi & Run).
 pose proof (scale_mono n P (proj2 N)) as Np.
 destruct (gap_range (scale P) n T (proj1 N) Np XB ltac:(lia) Tm) as (_ & _ & G4 & G).
 assert (Low:p4 (P0K ka)<=scale n).
 { rewrite p4_eq. apply scale_mono. change P with (2*P0K ka+2)%nat in Nl. lia. }
 pose proof (scale_pos n) as Sn. assert (Sq:scale n<=scale n*scale n) by (rewrite <-(Z.mul_1_r (scale n)) at 1; apply Z.mul_le_mono_nonneg_l;lia).
 destruct Pay as (Sc0 & Wp).
 set (tk:=shortToken n T) in *. set (sc:=shortCost q n T) in *.
 exists (Z.to_N (tk-2)),(q+n+2)%nat,(Z.to_nat (Z.of_nat w-4-sc)),(sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_nat w-4-sc))::R).
 split;[fold P;lia|]. split;[fold Y in Up;unfold tk;lia|]. split;[exact G4|].
 split.
 { rewrite sRuns_den,lin3d40_bridge.den_cons1. replace (S (q+n+2)) with (q+n+3)%nat by (clear;lia). rewrite Z_N_nat. reflexivity. }
 split;[exact Wp|]. intro l.
 destruct (short_walk q n T v i m (N.of_nat w) (leftOf ws) l R Bi ltac:(clear - W41;lia) V6 ltac:(rewrite nat_N_Z;exact Sc0)) as [Tk Sw].
 specialize (Run (N.of_nat w) l (den R 0inf) ltac:(clear - W41;lia)). rewrite Nat2N.id in Run.
 refine (progress_trans _ _ _ _ Run _). fold tk sc in Sw. rewrite nat_N_Z in Sw.
 replace (Z.to_N (tk-2)+2)%N with (Z.to_N tk) by (clear - Tk tk;unfold tk;lia). exact Sw.
Qed.
(* After taking out the variable term -32*4^n*T, at most 192 X^2
   cells pay for both the train and the longest possible frozen word.
   When the variable term is at most 64 X^2, a gap of 256 X^2 suffices. *)
Theorem bill_budget ka b q n T (w:nat) : let P:=PK ka in let X:=scale P in
 (q+n<=P+P)%nat -> (n<=P)%nat -> 1000000<=X -> p4 (P0K ka)<=X ->
 192*(X*X)-32*(scale n*T)<=Z.of_nat w -> billB ka b q n T w.
Proof.
 intros P X N Nn XB PX W. unfold billB. cbv zeta.
 pose proof (lin3xh4_merge.even_form n T) as E. pose proof (scale_mono n P Nn) as M.
 pose proof (scale_pos n) as H. fold X in M.
 assert (A:scale n*scale n<=X*X) by (apply Z.mul_le_mono_nonneg;lia).
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (LpN_Z (if b then q+n+2-1 else q+n+2)%nat) as Wd.
 fold (scale (S (if b then q+n+2-1 else q+n+2)%nat)) in Wd.
 pose proof (scale_mono (S (if b then q+n+2-1 else q+n+2)%nat) (3+(P+P)) ltac:(destruct b;lia)) as L.
 rewrite !scale_add in L. change (scale 3) with 64 in L. fold X in L. lia.
Qed.
End lin3ya5_price.

Module lin3ya5_walk.
(* At the frozen word only the entering side affects the price. The
   preceding trail and any following word are independent of this read. *)
Import lin3b2_rle lin3e108_l1s lin3e35_kap lin3e709_walk lin3e707_token lin3e707_cost lin3e20_zone lin3e111_marg lin3e714_reserve lin3f10_guard lin3i03_meter
 lin3e105_skel lin3f11_walk lin3e51_wakef lin3e213_train lin3e216_room lin3e223_place lin3e17_law lin3e714_train lin3e93_sweep lin3xt6_core lin3ya5_price.
Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3e714_reserve.margin.
Local Notation limit := lin3e714_train.limit.
Theorem read_word r k x b q s p rest : let Y:=p4 (upperP k) in
 x<=1 -> rOK r -> 3<=k -> P0K k<p<=upperP k -> 66<=q -> q+p+1<=lin3e707_train.ceiling k ->
 wordPriceB k b p rest ->
 (if b then margin r Y K1 (1-x) q 0 s else margin r Y KE x q 0 s) ->
 exists obj len e,StepM s obj len e /\ margin r Y K1 (1-x) (q+p+2+(if b then 0 else x)) 3 e /\
  forall y,obj y=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> y.
Proof.
 intros Y X R K P Q C Price M. unfold lin3e707_train.ceiling in C.
 destruct (large_scale k K) as (Big & A & _).
 assert (Cost:forall y,y<=q+p+1 -> (BQ y<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;lia. }
 assert (Room:forall i,P0K k<=i<=upperP k ->
   (BQ q<=Z.of_N (6*lin3b1_jump.LpN i) /\ Z.of_N (6*lin3b1_jump.LpN i)+40<=32*Y)%Z).
 { intros i I. pose proof (Cost q ltac:(lia)).
   pose proof (compare_p4 (P0K k) i ltac:(lia)). pose proof (compare_p4 i (upperP k) ltac:(lia)).
   pose proof (LpN_Z i) as L. rewrite <-p4_eq,fourS in L. unfold Y;lia. }
 assert (Word:forall y,lin3e51_wakef.fzB p ([S0]^^(N.to_nat (N.of_nat rest)) *> y)=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> y).
 { intro y. rewrite lin3e77_real.WOv_fzB by lia. rewrite Nat2N.id. reflexivity. }
 destruct Price as (Paid & Bound & Res). destruct b;cbn [lin3xw2_room.needB] in Paid,Bound,Res.
 - destruct (Room (p-1) ltac:(lia)) as (L & U). pose proof (Cost (q+p) ltac:(lia)).
   assert (Limit:q+p+1<=limit (upperP k)) by (eapply Nat.le_trans;[exact C|apply Nat.pow_le_mono_l;lia]).
   destruct (lin3v07_marg.short_word r (upperP k) p (1-x) q 0 s (N.of_nat rest) R ltac:(lia) ltac:(lia)
     Q Limit L U (lin3xw2_room.short_check p _ ltac:(lia) Paid) ltac:(lia) (or_introl eq_refl) M) as (e & E & Mf).
   rewrite Res in Mf. rewrite Nat.add_0_r. do 3 eexists. split;[exact E|]. exact (conj Mf Word).
 - destruct (Room p ltac:(lia)) as (L & U). pose proof (Cost (q+x+p) ltac:(lia)).
   destruct (lin3v07_zero.frozen_margin r (upperP k) x q 0 s p (N.of_nat rest) (proj1 R)
     ltac:(lia) ltac:(lia) ltac:(lia) L U Paid ltac:(lia) M) as (e & E & Mf).
   rewrite Res in Mf. replace (q+p+2+x) with (q+x+p+2) by lia.
   do 3 eexists. split;[exact E|]. exact (conj Mf Word).
Qed.
End lin3ya5_walk.
