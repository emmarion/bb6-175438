From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3xu5_head lin3e478_ratio lin3e478_gen lin3e478_seed lin3xt4_oser lin3xt4_gap lin3xt6_core lin3xt6_route lin3xt6_three lin3v21_three lin3w26_lean lin3e134_tok lin3e308_gate lin3b2_rle lin3d28_dd lin3e105_skel lin3e108_l1s lin3e137_cnt lin3e20_zone lin3e213_train lin3e216_room lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e224_class lin3e224_rear lin3e227_relay lin3e308_test lin3e331_unit lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e395_band lin3e51_sweepv lin3e703_balance lin3e703_open lin3e704_size lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e714_reserve lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3f01_enter lin3f01_tight lin3f10_guard lin3f10_stage lin3f11_trail lin3f11_walk lin3f14_child lin3f16_price lin3h05_origin lin3h94_fold lin3h94_tail lin3h96_series lin3i03_fold lin3i03_lead lin3i03_meter lin3i03_walk lin3i39_tail lin3i39_walk lin3i44_pass lin3r_rules lin3v21_tight lin3v21_walk lin3x75_room lin3x75_tail lin3x75_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d28_dd lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_cycle lin3e223_place lin3e224_rear lin3e221_blocks lin3e308_test lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e703_open lin3e703_balance lin3e704_size lin3e92_crossz lin3e224_class lin3f01_tight lin3f01_enter lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e331_unit lin3f01_tight lin3e707_train lin3f10_guard lin3f11_walk lin3f11_trail lin3e213_train lin3e216_room lin3f14_child lin3f10_stage lin3e709_walk lin3e714_reserve lin3e707_token lin3e707_cost lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h94_tail lin3h94_fold lin3h96_series lin3i39_walk lin3f16_price lin3e704_size lin3e703_open lin3e703_balance lin3e224_rear lin3e223_cycle lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i44_pass lin3v21_tight lin3v21_walk lin3x75_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3e478_ratio lin3e478_gen lin3e478_seed lin3e134_tok lin3xt6_route lin3xt4_gap lin3xu5_head.
Local Open Scope nat_scope.
(* lin3xu5_route: CROSSONE WITH A LEAN TRAIL HEAD (15/4 < R <= 5) AS ONE LAW OVER THE ROUTE INTERFACE, up to the pass; o = origin of the pairs (false: pinch, fold, child; true: line).
   one_route: the trail of a CrossOne stop with a lean head, on any Route o n, is a pass with exit lin3xt4_gap.gapP (KV or KE, the route's head digit, residue 3).  Level a variable.  Nothing here says that the machine never halts. *)
Theorem one_route o n (RT:Route o n) Q Fb s0 m0 R :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let g:=(bigToken s0 m0-2)%N in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) -> carryData ka (indexO o Q+8) (S (S (countO o Q))) s0 m0 ->
 ~enables ka j d -> leanHeadO o n k d -> 4<=u ->
 rt_land RT Fb k a d g R (gapP RT u d) R.
Proof.
 intros ka m k j d a u g L Count Gt Cd Bad (Lh1 & Lh2) U4.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K Gt) Cd))). }
 destruct (carried_token ka _ _ s0 m0 K Gt Cd) as ((Tlo & Thi) & Tm).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s0 m0)-2)%Z).
 { unfold g. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in Tlo,Thi,Tm.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact Tm. }
 pose proof (lin3e213_train.four_pos (upperP ka)) as Fp.
 destruct (lin3xt4_oser.series_one_lean o n Q g L Count Gt Bad Pay ltac:(fold ka;lia) Lh1 Lh2) as ((Ser & T14) & U1 & Sm & Ei).
 fold ka m k j d a u in Ser,T14,Sm,Ei.
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ 2*k+4<=cntA m o /\ 1<=d).
 { destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
   pose proof L as L'. apply correct_dateO in L'. assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
   unfold a,trailIndexO,pairBase,firstIndex,k,pairsO,i0K,d,twoExtra in *.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & N & D1).
 refine (gap_route o n RT Fb k a d g R A4 X N D1 Sm U4 Ser T14 ltac:(fold ka;lia) Rg _).
 fold ka.
 destruct (lin3x75_pass.price_one o n Q L Count Gt Bad) as (Ex & Price). fold ka k a d in Ex,Price.
 pose proof (refused_token ka _ d K D1 Ex Price) as Ct. rewrite cap_small in Ct.
 pose proof (Z.mul_div_le (tokJ ka (i0K ka+(a-2)+2) (d+2)-14) 3 ltac:(lia)) as Dv.
 assert (D0':(0<=(tokJ ka (i0K ka+(a-2)+2) (d+2)-14)/3)%Z) by (apply Z.div_pos;lia).
 pose proof (lin3e216_room.compare_p4 (PK ka+4) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as W.
 replace (PK ka+4) with (S (S (S (S (PK ka))))) in W by lia. rewrite !lin3e213_train.fourS in W.
 pose proof (compare_p4 (P0K ka) (upperP ka) ltac:(unfold upperP,Pnx,PK;lia)) as W0.
 pose proof (lin3e213_train.four_pos (PK ka)) as F0.
 unfold lin3v21_three.leanGap. rewrite Z2N.id by lia. lia.
Qed.
(* the exit's size without the two sides' correction: both sides end at oneW after the first saved gap *)
Definition oneW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t-(tailSeedO o (S n)+1).
Lemma gapW_side o n (RT:Route o n) u t : rt_x RT=1 -> 1<=t -> gapW RT u t=oneW RT u t+(if lastSide (rt_f RT) u then 1 else 0).
Proof.
 intros X T. unfold gapW,oneW,endS. rewrite X. cbn [lin3xt6_core.offX].
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tg.
 destruct (lastSide (rt_f RT) u);lia.
Qed.
