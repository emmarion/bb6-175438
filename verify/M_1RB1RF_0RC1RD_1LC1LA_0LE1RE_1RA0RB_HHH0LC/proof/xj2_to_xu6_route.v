(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial e103_to_xv8_ftr e105_to_e107_skel
 e105_to_e707_train e111_to_e612_bound e115_to_e362_gate e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e200_to_i39_walk
 e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e227_to_e335_child e259_to_i38_budget e331_pack_to_pack e33_to_e115_p10 e395_to_e761_measure
 e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e51_to_e93_frz e708_to_e709_stage e708_to_x04_series
 e714_to_x04_gap e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step
 e84_to_zq_form e89_to_e701_range e92_to_e509_factor f11_to_f80_f12_child f14_to_v16_word f15_to_w59_price h94_to_x28_fser v16_to_xt6_lser
 v21_cthree_to_cthree.
From L3 Require lin3xm8_core lin3xt6_route.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xu6_core.
(* The dead end of a lean unit in the closing six-gap, for the registers of all routes (head digit x = 1: pinch, fold, line; x = 0: child). gl cells of
   the gap are left, with residue 2; behind it stands a dead train with any word w in range. On whatever side b the register arrives, it leaves in KV
   with the head digit x and the word's residue; the size does not depend on the side once the walk's offset is counted.
   lean_two : the walk over the trail with a lean head, then the above (CrossTwo).
   lean_four : the same, then the frozen word behind the train (CrossFour). *)
(* a dead train read from KV or KE with either head digit, the death end true: always KV *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard
 lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3f11_walk lin3e37_lean
 lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep
 lin3xt6_core.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Lemma dead_v r k h q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q+(PK k-1))) ->
 (BQ (q+(PK k-1))<=Z.of_N g<=64*Y)%Z -> snugR r k KV h q 2 s ->
 exists d,vobj s (view k (OFull (g,[])))=Some d /\ margin (r+1) Y KV h (q+PK k+2) (rN g) d.
Proof.
 intros R0 R1 K Q C Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P & A & B).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 assert (Ex:exists x,PK k=S (S x)) by (exists (2*P0K k);unfold PK;lia).
 destruct Ex as (x & Ex).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as Sc.
 pose proof (inner_gap k (S x) ltac:(lia)) as (G1 & G2).
 replace (PK k-1) with (S x) in * by lia.
 unfold view. cbn [vobj core lastG].
 replace (dtsN (PK k)) with (dtsN (S (S x))) by (rewrite Ex;reflexivity).
 change (dtsN (S (S x))) with ((6*LpF (S x))%N::dtsN (S x)). cbn [vtrain].
 destruct (lin3v21_walk.rejoin_two r (p4 (PK k)) h q s _ ltac:(unfold rOK in R0;(clear - R0;lia)) ltac:(clear - A B;lia) ltac:(clear - B Sc;lia) ltac:(clear - Q;lia)
   F ltac:(exact (Z.le_trans _ _ _ Sc G1)) ltac:(clear - A B G2;lia)) as (a & E & Fa).
 rewrite E.
 assert (R2:rN (6*LpF (S x))=2) by apply lin3e111_int.six_res.
 rewrite R2 in Fa.
 destruct (units_any r k KE h q 2 a (S x) R0 K ltac:(discriminate) ltac:(lia) Q ltac:(left;reflexivity) Fa)
   as (c & Ec & Gc).
 rewrite Ec.
 pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf Gc) as G3.
 replace (q+PK k+2) with (3+(q+S x)) by lia.
 apply (end_r (r+1)%Z) with (k:=KE) (h:=h) (q:=q+S x);try assumption;try discriminate;try lia;reflexivity.
Qed.
Lemma dead_e r k h q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q+PK k)) ->
 (BQ (q+PK k)<=Z.of_N g<=64*Y)%Z -> snugR r k KE h q 2 s ->
 exists d,vobj s (view k (OFull (g,[])))=Some d /\ margin (r+1) Y KV h (q+PK k+3) (rN g) d.
Proof.
 intros R0 R1 K Q C Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P & A & B).
 assert (P1:1<=PK k<=PK k) by (unfold PK;lia).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 unfold view. cbn [vobj core lastG].
 destruct (units_any r k KE h q 2 s (PK k) R0 K ltac:(discriminate) P1 Q (or_introl eq_refl) F) as (a & E & G1).
 rewrite E. replace (q+PK k+3) with (3+(q+PK k)) by lia.
 pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf G1) as G2.
 apply (end_r (r+1)%Z) with (k:=KE) (h:=h) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
Qed.
(* one cell more when the child's register (x = 0) arrives on K1 *)
Definition sideS (x:nat) (b:bool) := match x with 0 => if b then 0 else 1 | _ => 0 end.
Theorem lean_end_dead_any r k x b w1 d1 gl (w:N) :
 x<=1 -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k -> 3*PK k+42<=w1 -> w1+PK k+12<=lin3e707_train.ceiling k ->
 (p4 (P0K k)<=Z.of_N gl<=Z.of_N (L6K k))%Z -> rN gl=2 ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z ->
 phaseX r k x b w1 d1 ->
 exists d2 d5,vend d1 true gl=Some d2 /\ vobj d2 (view k (OFull (w,[])))=Some d5 /\
  margin (r+1) (p4 (upperP k)) KV x (w1+PK k+5+sideS x b) (rN w) d5.
Proof.
 intros X01 R0 (R1 & Rc) K W64 Cw (Gl0 & Gl1) Gl2 (Wlo & Whi) Ph.
 destruct (large_scale k K) as (Big & B1 & B2).
 destruct (last_gap k K) as ((Gb1 & Gb2) & Gr).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (Sc:forall y,y<=w1+PK k+4 -> (BQ y<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in Cw. lia. }
 assert (Lk:forall y,w1+PK k<=y -> lin3xs6_rel.liftR r (p4 (upperP k)) y).
 { intros y Hy. apply lin3f14_child.lift_ok;[exact R0|]. unfold upperP,Pnx. lia. }
 pose proof (Sc w1 ltac:(lia)) as Sw.
 assert (FinV:forall d2 q,q=3+w1 -> snugR r k KV x q 2 d2 ->
   exists d5,vobj d2 (view k (OFull (w,[])))=Some d5 /\ margin (r+1) (p4 (upperP k)) KV x (w1+PK k+5) (rN w) d5).
 { intros d2 q -> M2. pose proof (Sc (3+w1+(PK k-1)) ltac:(lia)) as S1.
   destruct (dead_v r k x (3+w1) w _ d2 R0 R1 K ltac:(lia) ltac:(lia) Y64 (Lk (3+w1+(PK k-1)) ltac:(lia)) (conj (Z.le_trans _ _ _ S1 Wlo) Whi) M2) as (d5 & E5 & Me).
   exists d5. split;[exact E5|]. replace (w1+PK k+5) with (3+w1+PK k+2) by lia. exact Me. }
 assert (FinE:forall d2 q,w1+2<=q<=w1+3 -> snugR r k KE x q 2 d2 ->
   exists d5,vobj d2 (view k (OFull (w,[])))=Some d5 /\ margin (r+1) (p4 (upperP k)) KV x (q+PK k+3) (rN w) d5).
 { intros d2 q Hq M2. pose proof (Sc (q+PK k) ltac:(lia)) as S1.
   exact (dead_e r k x q w _ d2 R0 R1 K ltac:(lia) ltac:(lia) Y64 (Lk (q+PK k) ltac:(lia)) (conj (Z.le_trans _ _ _ S1 Wlo) Whi) M2). }
 destruct x as [|[|x]];[| |exfalso;clear -X01;lia];destruct b;cbn [phaseX sideS Nat.sub] in *;unfold snugR in Ph.
 - destruct (end_r r (p4 (PK k)) KE 0 w1 d1 gl KV 0 (3+w1) R0 ltac:(clear - B1 B2;lia) ltac:(clear - Big PKe W64;lia) ltac:(discriminate) Ph ltac:(clear - Gl0 Sw;lia) ltac:(clear - Gb2 Gl1;lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2. destruct (FinV d2 _ eq_refl M2) as (d5 & E5 & Me). exists d2,d5. split;[exact E2|]. split;[exact E5|]. rewrite Nat.add_0_r. exact Me.
 - destruct (end_r r (p4 (PK k)) K1 1 w1 d1 gl KE 0 (3+w1) R0 ltac:(lia) ltac:(lia) ltac:(discriminate) Ph ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2. destruct (FinE d2 (3+w1) ltac:(lia) M2) as (d5 & E5 & Me). exists d2,d5. split;[exact E2|]. split;[exact E5|].
   replace (w1+PK k+5+1) with (3+w1+PK k+3) by lia. exact Me.
 - destruct (end_r r (p4 (PK k)) KE 1 w1 d1 gl KV 1 (3+w1) R0 ltac:(clear - B1 B2;lia) ltac:(clear - Big PKe W64;lia) ltac:(discriminate) Ph ltac:(clear - Gl0 Sw;lia) ltac:(clear - Gb2 Gl1;lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2. destruct (FinV d2 _ eq_refl M2) as (d5 & E5 & Me). exists d2,d5. split;[exact E2|]. split;[exact E5|]. rewrite Nat.add_0_r. exact Me.
 - destruct (end_r r (p4 (PK k)) K1 0 w1 d1 gl KE 1 (2+w1) R0 ltac:(clear - B1 B2;lia) ltac:(clear - Big PKe W64;lia) ltac:(discriminate) Ph ltac:(clear - Gl0 Sw;lia) ltac:(clear - Gb2 Gl1;lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2. destruct (FinE d2 (2+w1) ltac:(lia) M2) as (d5 & E5 & Me). exists d2,d5. split;[exact E2|]. split;[exact E5|].
   replace (w1+PK k+5+0) with (2+w1+PK k+3) by lia. exact Me.
Qed.
(* the walk over the lean-headed trail in front of it: CrossTwo's trail *)
Theorem lean_two r k x f w0 t u n gl os w d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesT k gl n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=Z.of_N (L6K k))%Z -> rN gl=2 ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+t+x=w0+u*(PK k+3)+n+PK k+4 /\
  margin (r+1) (p4 (upperP k)) KV x q (rN w) e /\
  (forall R (y:side),den R 0inf=wordSide k (OFull (w,[])) y -> den (runsL k os R) 0inf=obj y).
Proof.
 intros X01 Xf R0 R1 K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) Lr Gl2 Wb D0.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (O2:offX x f u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),f;(clear - Xf;lia)|(clear;lia)]).
 destruct (series_walkX r k gl n _ u _ x X01 R0 K Ser f w0 d0 W0l ltac:(lia) D0) as (d1 & w1 & obj & len & Step & Ph & W0 & Eq).
 set (b:=lastSide f u) in *.
 assert (Os:offX x f u+sideS x b+x=2).
 { destruct x as [|[|x]];[|reflexivity|exfalso;clear -X01;lia]. pose proof (Xf eq_refl) as Ef. unfold b,lastSide. rewrite Ef. cbn [offX sideS]. unfold offM. destruct (Nat.even u);reflexivity. }
 destruct (lean_end_dead_any r k x b w1 d1 gl w X01 R0 R1 K ltac:(lia) ltac:(lia) Lr Gl2 Wb Ph) as (d2 & d5 & E2 & E5 & Me).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (StepB_trans _ _ _ _ _ _ _ (endB _ _ _ E2) (wordB _ _ _ _ E5))) as Run.
 eexists. do 2 eexists. exists d5. split;[exact Run|]. split;[|split;[exact Me|]].
 - clear - Os W0 b;lia.
 - intros R y HR. cbv beta. rewrite <-HR,lin3v21_three.end_obj,<-(Eq R). reflexivity.
Qed.
(* ... and the frozen word behind the train: CrossFour's trail.  K1, head digit 1-x; the size does not depend on x *)
Theorem lean_four r k x f w0 t u n gl os w cr d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesT k gl n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=Z.of_N (L6K k))%Z -> rN gl=2 ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z -> rN w=3 ->
 bchk p cr=true -> (p4 (P0K k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+t=w0+u*(PK k+3)+n+PK k+p+5 /\
  margin (r+1) (p4 (upperP k)) K1 (1-x) q (rN (cr-bneed p)) e /\
  (forall R (y:side),den R 0inf=wordSide k (OFull (w,[])) (itemV (Bword (PK k) cr) y) -> den (runsL k os R) 0inf=obj y).
Proof.
 intros p X01 Xf R0 R1 K Ser U N T8 W0 Lr Gl2 Wb Wr Bc (Clo & Chi) D0.
 destruct (lean_two r k x f w0 t u n gl os w d0 X01 Xf R0 R1 K Ser U N T8 W0 Lr Gl2 Wb D0) as (q & obj & len & d5 & Step & Q & Me & Eq).
 rewrite Wr in Me. destruct R1 as (R1 & Rc). destruct U as (U4 & Ub). destruct N as (N1 & Tb). destruct W0 as (W0l & W0h).
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Lim:q+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. clear -Q Mu Mv Tb Sq W0h. nia. }
 assert (Qc:q+p+1<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. clear -Q Mu Mv Tb Sq W0h. nia. }
 assert (Q66:66<=q) by (clear -Q W0l Big PKe T8 Mu4 X01;lia).
 assert (Bq:forall y,y<=q+p+1 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. exact (small_cost (P0K k) y ltac:(clear - Big;lia) ltac:(clear - B1 Clo Hy Qc p;lia)). }
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (Bq q ltac:(lia)) as V0. pose proof (Bq (q-1+p) ltac:(lia)) as V1. pose proof (Bq (q+p) ltac:(lia)) as V2. pose proof (Bq (q+p+1) ltac:(clear - p;lia)) as V3.
 assert (Fin:exists e q2,vitemV d5 (Bword (PK k) cr)=Some e /\ q2=q+p+1+x /\ margin (r+1) (p4 (upperP k)) K1 (1-x) q2 (rN (cr-bneed p)) e).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [Nat.sub].
   - destruct (lin3f14_frozen.frozen_word (r+1) (upperP k) (PK k) false q d5 cr R1
       ltac:(clear - Big PKe UPe;lia) ltac:(fold p;unfold p;(clear - Big PKe UPe;lia)) Q66 ltac:(fold p;(clear - Lim p;lia)) ltac:(fold p;(clear - B1 Clo Cp Lz V0 p;lia)) ltac:(fold p;(clear - B1 Clo Cp Cu Lz p;lia)) Bc ltac:(fold p;(clear - B1 Chi Clo V1 p;lia)) Me) as (e & E & Mf).
     cbv zeta in Mf. fold p in Mf. exists e. eexists. split;[exact E|]. split;[|exact Mf]. lia.
   - destruct (lin3v16_word.frozen_dead (r+1) (upperP k) (PK k) false q d5 cr
       R1 ltac:(clear - Big PKe UPe;lia) ltac:(fold p;unfold p;(clear - Big PKe UPe;lia)) Q66 ltac:(fold p;(clear - Lim p;lia))
       ltac:(fold p;(clear - B1 Clo Cp Lz V0 p;lia)) ltac:(fold p;(clear - B1 Clo Cp Cu Lz p;lia)) Bc ltac:(fold p;(clear - B1 Clo V2 p;lia)) ltac:(fold p;(clear - B1 Chi Clo V3 p;lia)) Me) as (e & E & Mf).
     cbv zeta in Mf. fold p in Mf. exists e. eexists. split;[exact E|]. split;[|exact Mf]. lia. }
 destruct Fin as (e & q2 & E & Q2 & Mf).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (itemB _ _ _ E)) as Run.
 exists q2. do 2 eexists. exists e. split;[exact Run|]. split;[|split;[exact Mf|]].
 - lia.
 - intros R y HR. exact (Eq R _ HR).
Qed.
End lin3xu6_core.

Module lin3xj2_trail.
(* CrossFour on the line with a lean unit at the trail's head: the trail (trail_leanO) and the exit (exit_leanO). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e213_pair lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind
 lin3f01_enter lin3e331_unit lin3e707_train lin3f10_guard lin3f11_walk lin3e213_train lin3e216_room lin3e123_tg lin3f14_child lin3e709_walk
 lin3e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3h94_tail lin3h94_fold lin3h96_walk lin3i03_meter
 lin3i03_walk lin3i03_fold lin3i03_lead lin3i39_walk lin3e51_wakef lin3e17_law lin3f15_child lin3f12_gap lin3f13_dead lin3e83_law lin3e709_stage
 lin3f10_stage lin3v21_tight lin3v21_fser lin3v21_walk lin3e93_sweep.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem trail_leanO o n Fb h a t w cr (Rr0:list run) :
 let k:=level n in let m:=S n in let u:=turnsLeftO o m h in
 Nat.even m=true -> leftCountO o m=1 -> 6<=k ->
 (p4 (P0K k)<=Z.of_N (leanGap k (i0K k+(a-2)) t (L6K k)))%Z -> (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z ->
 seriesT k (leanGap k (i0K k+(a-2)) t (L6K k)) t (tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t (L6K k) [] (finalPlanO o n h)) ->
 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 (256*(p4 (PK k)*p4 (PK k))<=Z.of_nat w<=2048*(p4 (PK k)*p4 (PK k)))%Z -> (Z.of_nat w mod 4=3)%Z ->
 rearPrice k cr -> lin3e105_skel.rN (N.of_nat cr-bneed (2*PK k+3))%N=3 ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  lin3e714_reserve.margin 9 (p4 (upperP k)) K1 0 (4*PK k+12+u*(PK k+3)+t) 3 e /\
  den (rearRunsO o n h a t (L6K k) (trainRuns (PK k) w (olderRuns k cr Rr0))) 0inf=obj (den Rr0 0inf).
Proof.
 intros k m u Ev Lc K7 Lr T14 Ser T1 Sm U4 (G1 & G2) G3 (Bc & Lo & Hi) Rs d0 [P D0].
 change (S m+2) with k in D0.
 assert (K:3<=k) by lia.
 set (O:=Rr0) in *. set (Rr:=olderRuns k cr O) in *.
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;(clear;lia)).
 assert (Ub:u<=P0K k) by (clear - Big Cs Sm T1 k m u; lia). assert (Tb:t<=P0K k) by (clear - Big Cs Sm U4 k m u; lia).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). (clear - H k u; lia). }
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. (clear - k; lia). }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by (clear - k;lia).
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by (clear - B1 B2 Lo Up k; lia).
 assert (S4:(p4 (sizeM k)=256*(p4 (PK k)*p4 (PK k)))%Z).
 { unfold sizeM,PEof. replace (2*PK k+4) with (4+(PK k+PK k)) by lia.
   rewrite !p4_addZ. reflexivity. }
 pose proof (compare_p4 (sizeM k) (upperP k) ltac:(unfold sizeM,PEof,upperP,Pnx;(clear - Big PKe k; lia))) as Us.
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;(clear - B1 B2 k; lia)).
 assert (Wr:lin3e105_skel.rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN.
   assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact G3). (clear - AA B1 B2 G3 Lo S4 Us X k; (clear - AA B1 B2 G3 Lo S4 Us X k; lia)). }
 set (p:=2*PK k+3) in *.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;(clear - k; lia)).
 assert (Lim:2*lin3e707_train.ceiling k<=lin3e714_train.limit (upperP k)).
 { unfold lin3e707_train.ceiling,lin3e714_train.limit,upperP,Pnx,PK.
   pose proof (Nat.pow_le_mono_l (2*(4*P0K k+16)) (4*(4*(2*P0K k+2)+8)+16) 2 ltac:(lia)) as H.
   rewrite !Nat.pow_2_r in *. (clear - Big H k; lia). }
   destruct (series_walkT 8 k _ t _ u _ R8 K Ser false (PK k+7) d0 ltac:((clear - Big PKe k; lia)) ltac:((clear - Big Cl Cs Mu PKe Sm U4 UPe k m u; lia)) D1)
     as (d1 & w1 & obj & len & Step & Ph & I & Eq).
   set (b:=lastSide false u) in *.
   destruct (last_gap k K) as ((Gb1 & Gb2) & Gr).
   set (i:=i0K k+(a-2)) in *.
   set (gl:=leanGap k i t (L6K k)) in *.
   assert (Gl:(Z.of_N gl<=Z.of_N (L6K k))%Z /\ lin3e105_skel.rN gl=2).
   { assert (Pg:(0<Z.of_N gl)%Z) by (clear - B1 Lo Lr Y64 gl k p; lia).
     unfold gl,leanGap in Pg |- *.
     pose proof (Z.mul_div_le (tokJ k (i+2) (t+2)-14) 3 ltac:((clear; lia))) as Dv.
     assert (D0':(0<=(tokJ k (i+2) (t+2)-14)/3)%Z) by (apply Z.div_pos;(first [clear - T14 i k; lia | clear; lia | lia])).
     split;[(clear - Lo Pg T14 Y64 i k p; lia)|]. rewrite gap_res by (clear - Pg i k; lia). exact Gr. }
   destruct Gl as (Gl1 & Gl2).
   assert (Cw:w1+PK k+p+8<=lin3e707_train.ceiling k) by (unfold p;(clear - Big Cl Cs I Mu PKe Sm U4 UPe k m u; lia)).
   pose proof (small_cost (P0K k) w1 ltac:((clear - Big k; lia)) ltac:(unfold lin3e707_train.ceiling in Cw;(clear - Big Cw PKe k p; lia))) as Sw.
   pose proof (small_cost (P0K k) (w1+PK k+2) ltac:((clear - Big k; lia)) ltac:(unfold lin3e707_train.ceiling in Cw;(clear - Big Cw PKe k p; lia))) as Sc.
   set (qq:=w1+PK k+5) in *.
   assert (Dead:exists d2 d5,vend d1 true gl=Some d2 /\
     vobj d2 (view k (OFull (N.of_nat w,[])))=Some d5 /\
     margin 9 (p4 (upperP k)) KV 1 qq 3 d5).
   { destruct b;cbn [phase_r] in Ph.
     - destruct (end_r 8 (p4 (PK k)) KE 1 w1 d1 gl KV 1 (3+w1) R8 ltac:((clear - B1 B2 Lo Y64 k p; lia)) ltac:((clear - Big I PKe T1 U4 UPe k m u; lia)) ltac:(discriminate)
         Ph ltac:((clear - Lo Lr Sw Y64 gl k p; lia)) ltac:((clear - Gb2 Gl1 Lo Y64 gl k p; lia)) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (lin3xu6_core.dead_v 8 k 1 (3+w1) (N.of_nat w) (p4 (upperP k)) d2 R8 R9 K ltac:((clear - Big I PKe T1 U4 UPe k m u; lia)) ltac:((clear - Big Cl Cs I Mu PKe Sm U4 UPe k m u; lia)) Y64
         (lift_ok 8 (upperP k) (3+w1+(PK k-1)) R8 ltac:(unfold upperP,Pnx;(clear - Big I Mu4 PKe T1 U4 k m u; lia)))
         ltac:(replace (3+w1+(PK k-1)) with (w1+PK k+2) by (clear - Big Lo PKe Y64 k p; lia);rewrite nat_N_Z;(clear - AA B1 B2 G1 G2 G3 Lo S4 Sc Us Y64 k p; lia)) M2) as (d5 & E5 & Me).
       exists d2,d5. split;[exact E2|]. split;[exact E5|].
       rewrite Wr in Me. unfold deadR in Me. replace qq with (3+w1+PK k+2) by (unfold qq;(clear - k; lia)). exact Me.
     - destruct (end_r 8 (p4 (PK k)) K1 0 w1 d1 gl KE 1 (2+w1) R8 ltac:((clear - B1 B2 Lo Y64 k p; lia)) ltac:((clear - Big I PKe T1 U4 UPe k m u; lia)) ltac:(discriminate)
         Ph ltac:((clear - Lo Lr Sw Y64 gl k p; lia)) ltac:((clear - Gb2 Gl1 Lo Y64 gl k p; lia)) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2.
       destruct (dead_liftR 8 k false (2+w1) 2 (N.of_nat w) (p4 (upperP k)) d2 R8 R9 K ltac:((clear - Big I PKe T1 U4 UPe k m u; lia)) ltac:((clear - Big Cw PKe k p; lia))
         (or_introl eq_refl) Y64
         (lift_ok 8 (upperP k) (2+w1+PK k) R8 ltac:(unfold upperP,Pnx;(clear - Big I Mu4 PKe T1 U4 k m u; lia)))
         ltac:(replace (2+w1+PK k) with (w1+PK k+2) by (clear - k;lia);rewrite nat_N_Z;(clear - AA B1 B2 G1 G2 G3 Lo S4 Sc Us Y64 k p; lia)) M2) as (d5 & E5 & Me).
       exists d2,d5. split;[exact E2|]. split;[exact E5|].
       rewrite Wr in Me. unfold deadR in Me. replace qq with (2+w1+PK k+3) by (unfold qq;(clear - k; lia)). exact Me. }
   destruct Dead as (d2 & d5 & E2 & E5 & Me).
   assert (Qc2:qq+p+1<=(4*P0K k+16)^2).
   { rewrite Nat.pow_2_r. unfold qq,p. rewrite PKe in *. (clear - Big Cs I Mu Sm U4 UPe k m u; lia). }
   assert (Q66:66<=qq) by (unfold qq;(clear - Big I PKe T1 U4 UPe k m u; lia)).
   pose proof (small_cost (P0K k) qq ltac:((clear - Big k; lia)) ltac:((clear - Big PKe Qc2 k p qq; lia))) as V0.
   pose proof (small_cost (P0K k) (qq+p) ltac:((clear - Big k; lia)) ltac:(clear - Qc2 k p qq;lia)) as V1.
   pose proof (small_cost (P0K k) (qq+p+1) ltac:(clear - Big k;lia) ltac:(clear - Qc2 k p qq;lia)) as V2.
   pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (compare_p4 (P0K k) p ltac:(unfold p;(clear - Big PKe k; lia))) as Cp.
   pose proof (compare_p4 p (upperP k) ltac:(unfold p;(clear - Big PKe UPe k; lia))) as Cu.
   destruct (lin3v16_word.frozen_dead 9 (upperP k) (PK k) false qq d5 (N.of_nat cr)
     ltac:(unfold rOK;(clear;lia)) ltac:((clear - Big PKe UPe k; lia)) ltac:(fold p;(clear - Big PKe UPe k p; lia)) ltac:(clear - Q66 qq;lia) ltac:(fold p;rewrite Nat.pow_2_r in Qc2;(clear - Big Cl Cw Lim T1 Tb k p qq; lia))
     ltac:(fold p;(clear - B1 Cp Lo Lz V0 Y64 k p qq; lia)) ltac:(fold p;(clear - AA B1 B2 Cu Lz S4 Us k p; lia)) Bc ltac:(fold p;(clear - AA B2 Lo S4 Us V1 Y64 k p qq; lia)) ltac:(fold p;(clear - AA B2 Hi Lo S4 Us V2 Y64 k p qq; lia)) Me) as (e & E & Mf).
   fold p in Mf. rewrite Rs in Mf.
   assert (E2':vobj d1 (lin3e51_sweepv.OA [] gl)=Some d2) by exact E2.
   pose proof (StepM_trans _ _ _ _ _ _ _ Step
     (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E2')
     (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E5) (vitemVM_ok _ _ _ E)))) as Run.
   do 2 eexists. exists e.
   split;[exact Run|]. split.
   + replace (4*PK k+12+u*(PK k+3)+t) with (qq+p+2) by (unfold qq,p;(clear - I k u; lia)).
     exact Mf.
   + symmetry. cbv beta. rewrite <-(older_item k cr O). fold Rr. rewrite <-(dead_render k w Rr).
     cbn [lin3e51_sweepv.objsV map lin3d25_train.trainR].
     rewrite <-(Eq (trainRuns (PK k) w Rr)).
     reflexivity.
Qed.
Theorem exit_leanO o n Fb h a t w cr (Rr0:list run) src :
 let k:=level n in let m:=S n in let u:=turnsLeftO o m h in
 Nat.even m=true -> leftCountO o m=1 -> 6<=k ->
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 (p4 (P0K k)<=Z.of_N (leanGap k (i0K k+(a-2)) t (L6K k)))%Z -> (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z ->
 seriesT k (leanGap k (i0K k+(a-2)) t (L6K k)) t (tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t (L6K k) [] (finalPlanO o n h)) ->
 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 (256*(p4 (PK k)*p4 (PK k))<=Z.of_nat w<=2048*(p4 (PK k)*p4 (PK k)))%Z -> (Z.of_nat w mod 4=3)%Z ->
 rearPrice k cr -> lin3e105_skel.rN (N.of_nat cr-bneed (2*PK k+3))%N=3 ->
 tailAtO o n (Lres m Fb) h a t (L6K k) (trainRuns (PK k) w (olderRuns k cr Rr0)) src ->
 exists dst,src -[tm]->+ dst /\
  lin3i44_pass.enteredM (lin3e395_band.initial_width m Fb) m true (4*PK k+12+u*(PK k+3)+t) 3 Rr0 dst.
Proof.
 intros k m u Ev One K7 Xa N0 Lr T14 Ser T1 Sm U4 G12 G3 RP Rs At.
 destruct (met_final_foldO o n Fb h a t _ _ src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO o n Fb h a t _ _ c2 Ev One F) as (mid & R3 & Fr).
 set (Qe:=fun e:sst=>lin3i39_walk.entryR 9 (p4 (upperP (S m+2))) true (4*PK k+12+u*(PK k+3)+t) 3 e).
 assert (St:forall s0,frontP m Fb s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO o n h a t (L6K k) (trainRuns (PK k) w (olderRuns k cr Rr0))) 0inf=ob (den Rr0 0inf)).
 { intros s0 F0. exact (trail_leanO o n Fb h a t w cr Rr0 Ev One K7 Lr T14 Ser T1 Sm U4 G12 G3 RP Rs s0 F0). }
 destruct (met_step _ m (frontP m Fb) Qe _ (den Rr0) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
End lin3xj2_trail.

Module lin3xm9_core.
(* The register reads the part of the closing gap that a lean unit leaves, then the dead train with its word (lean_dead). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e213_pair lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind
 lin3f01_enter lin3e331_unit lin3e707_train lin3f10_guard lin3f11_walk lin3e213_train lin3e216_room lin3e123_tg lin3f14_child lin3e709_walk
 lin3e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3h94_tail lin3h94_fold lin3h96_walk lin3i03_meter
 lin3i03_walk lin3i03_fold lin3i03_lead lin3i39_walk lin3e51_wakef lin3e17_law lin3f15_child lin3f12_gap lin3f13_dead lin3e83_law lin3e709_stage
 lin3f10_stage lin3v21_tight lin3v21_fser lin3v21_walk lin3e93_sweep.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem lean_dead k b w1 d1 (gl w:N) :
 3<=k -> 4*PK k+42<=w1 -> w1+PK k+11<=lin3e707_train.ceiling k ->
 (p4 (P0K k)<=Z.of_N gl)%Z -> (Z.of_N gl<=Z.of_N (L6K k))%Z -> lin3e105_skel.rN gl=2 ->
 (2*p4 (upperP k)<=Z.of_N w<=64*p4 (upperP k))%Z -> lin3e105_skel.rN w=3 ->
 phase_r 8 k b w1 d1 ->
 exists d2 d5,vend d1 true gl=Some d2 /\
  vobj d2 (view k (OFull (w,[])))=Some d5 /\
  lin3e714_reserve.margin 9 (p4 (upperP k)) KV 1 (w1+PK k+5) 3 d5.
Proof.
 intros K W1 Cw Lr Gl1 Gl2 Wb Wr Ph.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 pose proof (last_gap k K) as ((Gb1 & Gb2) & _).
 pose proof (small_cost (P0K k) w1 ltac:(lia) ltac:(unfold lin3e707_train.ceiling in Cw;lia)) as Sw.
 pose proof (small_cost (P0K k) (w1+PK k+2) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in Cw;lia)) as Sc.
 destruct b;cbn [phase_r] in Ph.
 - destruct (end_r 8 (p4 (PK k)) KE 1 w1 d1 gl KV 1 (3+w1) R8 ltac:(lia) ltac:(lia) ltac:(discriminate)
     Ph ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2.
   destruct (lin3xu6_core.dead_v 8 k 1 (3+w1) w (p4 (upperP k)) d2 R8 R9 K ltac:(lia) ltac:(lia) Y64
     (lift_ok 8 (upperP k) (3+w1+(PK k-1)) R8 ltac:(unfold upperP,Pnx;lia))
     ltac:(replace (3+w1+(PK k-1)) with (w1+PK k+2) by lia;lia) M2) as (d5 & E5 & Me).
   exists d2,d5. split;[exact E2|]. split;[exact E5|].
   rewrite Wr in Me. unfold deadR in Me. replace (w1+PK k+5) with (3+w1+PK k+2) by lia. exact Me.
 - destruct (end_r 8 (p4 (PK k)) K1 0 w1 d1 gl KE 1 (2+w1) R8 ltac:(lia) ltac:(lia) ltac:(discriminate)
     Ph ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2.
   destruct (dead_liftR 8 k false (2+w1) 2 w (p4 (upperP k)) d2 R8 R9 K ltac:(lia) ltac:(lia)
     (or_introl eq_refl) Y64
     (lift_ok 8 (upperP k) (2+w1+PK k) R8 ltac:(unfold upperP,Pnx;lia))
     ltac:(replace (2+w1+PK k) with (w1+PK k+2) by lia;lia) M2) as (d5 & E5 & Me).
   exists d2,d5. split;[exact E2|]. split;[exact E5|].
   rewrite Wr in Me. unfold deadR in Me. replace (w1+PK k+5) with (2+w1+PK k+3) by lia. exact Me.
Qed.
End lin3xm9_core.

Module lin3xm9_trail.
(* The trail of CrossTwo on the line: trail_twoW for a slack or full head, trail_twoL for a lean unit in the closing gap. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e213_pair lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind
 lin3f01_enter lin3e331_unit lin3e707_train lin3f10_guard lin3f11_walk lin3e213_train lin3e216_room lin3e123_tg lin3f14_child lin3e709_walk
 lin3e714_reserve lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3h94_tail lin3h94_fold lin3h96_walk lin3i03_meter
 lin3i03_walk lin3i03_fold lin3i03_lead lin3i39_walk lin3e51_wakef lin3e17_law lin3f15_child lin3e83_law lin3e709_stage lin3f10_stage lin3v21_tight
 lin3v21_fser lin3v21_walk lin3e93_sweep lin3e227_relay lin3e221_blocks lin3h05_origin lin3k_phi lin3f12_gap lin3f13_dead.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem trail_twoW o n Fb Q w Rr :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let g:=N.of_nat (6*Lp (PK ka)) in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 seriesW ka g (S d) (tailSeedO o m+1) u (trlO ka (i0K ka+(a-2)) (S d) g [] (finalPlanO o n h)) ->
 2*S d+2*u<=cntA m o+2 -> 4<=u -> (2*p4 (upperP ka)<=Z.of_nat w<=64*p4 (upperP ka))%Z ->
 forall d0,frontP m Fb d0 ->
 exists obj len e q,StepM d0 obj len e /\
  q+(if b then 1 else 0)=2*PK ka+7+u*(PK ka+3)+S d /\
  deadR 9 (p4 (upperP ka)) b q (lin3e105_skel.rN (N.of_nat w)) e /\
  den (rearRunsO o n h a (S d) g (trainRuns (PK ka) w Rr)) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m k j d h a u g b Ev Lc L Count Ser Sm U4 (Wlo & Whi) d0 [P D0].
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Hg:g=L6K ka) by (unfold g;apply six_gap).
 pose proof (count_smallO o n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (Ub:u<=P0K ka) by (clear - Big Cs Sm d ka m u;lia). assert (Tb:S d<=P0K ka) by (clear - Big Cs Sm U4 d ka m u; lia).
 assert (C:PK ka+7+u*(PK ka+3)+S d+2<=lin3e707_train.ceiling ka+(2+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). (clear - Big Count Cs H Sm Ts U4 d ka m u; nia). }
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 destruct (series_walkR 8 ka g (S d) _ u _ R8 K Ser false (PK ka+7) d0
   ltac:(unfold PK;(clear - Big ka; lia)) C D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with b in Lv,I.
 assert (PKb:422<=PK ka) by (unfold PK;(clear - Big Hg g ka;lia)).
 assert (Mu:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 rewrite Hg in *.
 destruct (gap_trainR 8 ka b w1 xs (L6K ka) d1 R8 K ltac:((clear - PKb U4 W0 ka u; lia)) ltac:(destruct b;(clear - C Hg I d g ka u; lia)) Bx
   (proj1 (last_gap ka K)) Lv) as (d2 & V & Af).
 set (q2:=w1+length xs+(if b then 0 else 1)) in *.
 set (c:=resM b xs (L6K ka)) in *.
 assert (Cc:c=2 \/ c=4).
 { unfold c,resM. rewrite (proj2 (last_gap ka K)). destruct b;[destruct xs|];auto. }
 assert (Q2:q2+3=PK ka+7+u*(PK ka+3)+S d) by (unfold q2;destruct b;(clear - Hg I d g ka u; lia)).
 assert (C2:q2+PK ka+1<=lin3e707_train.ceiling ka).
 { unfold PK,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r in *.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). (clear - C Cc Cs H Mu PKb Q2 Sm U4 Ub b c d h ka m q2 u; (clear - C Cc Cs H Mu PKb Q2 Sm U4 b c d ka m q2 u; nia)). }
 pose proof (small_cost (P0K ka) (q2+PK ka) ltac:(clear - Big ka;lia) ltac:(unfold lin3e707_train.ceiling in C2;(clear - C2 ka q2; lia))) as Sc.
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. (clear - PKb U4 ka u; lia). }
 assert (Y64:(64<=p4 (upperP ka))%Z) by (clear - B1 B2 Hg Up g ka; lia).
 destruct (dead_liftR 8 ka b q2 c (N.of_nat w) (p4 (upperP ka)) d2 R8 R9 K ltac:(clear - PKb U4 W0 b ka q2 u;lia) C2 Cc Y64
   (lift_ok 8 (upperP ka) (q2+PK ka) R8 ltac:(unfold upperP,Pnx;(clear - Mu PKb U4 W0 b ka q2 u; lia)))
   ltac:(rewrite nat_N_Z;(clear - B2 Sc Up Whi Wlo Y64 ka q2; lia)) Af) as (e & E & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) (wordM_law _ _ _ _ E))) as Run.
 do 2 eexists. exists e,(q2+PK ka+(if b then 2 else 3)).
 split;[exact Run|]. split;[destruct b;(clear - Hg Q2 d g ka q2 u; lia)|]. split;[exact Me|].
 symmetry. cbv beta. rewrite <-(dead_render ka w Rr),<-markers,<-(Eq (trainRuns (PK ka) w Rr)). reflexivity.
Qed.
Theorem trail_twoL o n Fb Q w Rr :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 (p4 (P0K ka)<=Z.of_N (leanGap ka i (S d) (L6K ka)))%Z -> (14<tokJ ka (i+2) (S d+2))%Z ->
 seriesT ka (leanGap ka i (S d) (L6K ka)) (S d) (tailSeedO o m+1) u (trlO ka i (S d) (L6K ka) [] (finalPlanO o n h)) ->
 2*S d+2*u<=cntA m o+2 -> 4<=u -> (2*p4 (upperP ka)<=Z.of_nat w<=64*p4 (upperP ka))%Z -> lin3e105_skel.rN (N.of_nat w)=3 ->
 forall d0,frontP m Fb d0 ->
 exists obj len e q,StepM d0 obj len e /\
  q=2*PK ka+7+u*(PK ka+3)+S d /\
  deadR 9 (p4 (upperP ka)) false q 3 e /\
  den (rearRunsO o n h a (S d) (L6K ka) (trainRuns (PK ka) w Rr)) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m k j d h a u i Ev Lc L Count Lr T14 Ser Sm U4 (Wlo & Whi) Wr d0 [P D0].
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (count_smallO o n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (Ub:u<=P0K ka) by lia. assert (Tb:S d<=P0K ka) by lia.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (Mu:u*(PK ka+3)<=P0K ka*(2*P0K ka+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Sq:211*P0K ka<=P0K ka*P0K ka) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K ka*(2*P0K ka+5)=2*(P0K ka*P0K ka)+5*P0K ka) by lia.
 assert (Mu4:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 set (gl:=leanGap ka i (S d) (L6K ka)) in *.
 destruct (series_walkT 8 ka gl (S d) _ u _ R8 K Ser false (PK ka+7) d0 ltac:(clear - Big PKe ka;lia) ltac:(clear - Big Cl Mu PKe Tb d ka u;lia) D1)
   as (d1 & w1 & obj & len & Step & Ph & I & Eq).
 assert (Gl:(Z.of_N gl<=Z.of_N (L6K ka))%Z /\ lin3e105_skel.rN gl=2).
 { assert (Pg:(0<Z.of_N gl)%Z) by (clear - B1 Lr gl ka;lia).
   unfold gl,leanGap in Pg |- *.
   pose proof (Z.mul_div_le (tokJ ka (i+2) (S d+2)-14) 3 ltac:(lia)) as Dv.
   assert (D0':(0<=(tokJ ka (i+2) (S d+2)-14)/3)%Z) by (apply Z.div_pos;(first [clear - T14 d i ka; lia | clear; lia | lia])).
   split;[(clear - Pg T14 d i ka;lia)|]. rewrite gap_res by (clear - Pg d i ka;lia). exact (proj2 (last_gap ka K)). }
 destruct Gl as (Gl1 & Gl2).
 destruct (lin3xm9_core.lean_dead ka (lastSide false u) w1 d1 gl (N.of_nat w) K ltac:(clear - Big I Mu4 PKe U4 d h ka m u;lia) ltac:(clear - Big Cl I Mu PKe Tb d ka u;lia) Lr Gl1 Gl2
   ltac:(rewrite nat_N_Z;exact (conj Wlo Whi)) Wr Ph) as (d2 & e & E2 & E5 & Me).
 assert (E2':vobj d1 (lin3e51_sweepv.OA [] gl)=Some d2) by exact E2.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E2') (wordM_law _ _ _ _ E5))) as Run.
 do 2 eexists. exists e,(w1+PK ka+5).
 split;[exact Run|]. split;[lia|]. split;[exact Me|].
 symmetry. cbv beta. rewrite <-(dead_render ka w Rr).
 cbn [lin3e51_sweepv.objsV map lin3d25_train.trainR].
 rewrite <-(Eq (trainRuns (PK ka) w Rr)). reflexivity.
Qed.
End lin3xm9_trail.

Module lin3xu6_route.
(* CrossTwo and CrossFour with a lean head for every route: the pass that ends behind the dead train (dead_route) and the one that also reads the frozen
   word behind it (word_route). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_pin lin3e478_moves lin3e331_unit lin3f01_tight
 lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone
 lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e700_space
 lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard
 lin3e787_stop lin3e709_render lin3xu6_core.
Local Opaque trailIndex measured previousGaps.
Definition deadW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+PK (level n)+4-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT.
Definition deadP {o n} (RT:Route o n) u t c (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV (rt_x RT) (deadW RT u t) c e.
Definition wordW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+PK (level n)+(2*PK (level n)+3)+5-(lin3h94_tail.tailSeedO o (S n)+1).
Definition wordP {o n} (RT:Route o n) u t c (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (wordW RT u t) c e.
Local Notation leanGap := lin3v21_fser.leanGap.
Theorem dead_route o n (RT:Route o n) Fb h a t (w:N) R Rr :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let gl:=leanGap k (i0K k+(a-2)) t (L6K k) in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 seriesT k gl t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t (L6K k) [] (plan k (lin3h94_tail.tailOffsetO o m) (u-1))) ->
 (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z -> (p4 (P0K k)<=Z.of_N gl)%Z ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z ->
 den R 0inf=wordSide k (OFull (w,[])) (den Rr 0inf) ->
 rt_land RT Fb h a t (L6K k) R (deadP RT u t (lin3e105_skel.rN w)) Rr.
Proof.
 intros m k u gl A4 Xa N T1 Sm U4 Ser T14 Lr Wb HR.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 destruct (lin3xm8_core.lean_gap_left k (i0K k+(a-2)) t K Lr T14) as (Gl1 & Gl2). fold gl in Gl1,Gl2.
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (lean_two (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t gl _ w d0 X1 Xf R0 R1 K Ser ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Tag m;lia) Sz (conj Lr Gl1) Gl2 Wb D0)
   as (q & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold deadP,deadW. fold k m. replace (rt_w RT+u*(PK k+3)+t+PK k+4-(lin3h94_tail.tailSeedO o m+1)-rt_x RT) with q by lia. exact M.
 - exact (Eq R _ HR).
Qed.
Theorem word_route o n (RT:Route o n) Fb h a t (w cr:N) R Rr :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let gl:=leanGap k (i0K k+(a-2)) t (L6K k) in let p:=2*PK k+3 in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 seriesT k gl t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t (L6K k) [] (plan k (lin3h94_tail.tailOffsetO o m) (u-1))) ->
 (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z -> (p4 (P0K k)<=Z.of_N gl)%Z ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z -> lin3e105_skel.rN w=3 ->
 bchk p cr=true -> (p4 (P0K k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 den R 0inf=wordSide k (OFull (w,[])) (itemV (Bword (PK k) cr) (den Rr 0inf)) ->
 rt_land RT Fb h a t (L6K k) R (wordP RT u t (lin3e105_skel.rN (cr-bneed p))) Rr.
Proof.
 intros m k u gl p A4 Xa N T1 Sm U4 Ser T14 Lr Wb Wr Bc Cw HR.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 destruct (lin3xm8_core.lean_gap_left k (i0K k+(a-2)) t K Lr T14) as (Gl1 & Gl2). fold gl in Gl1,Gl2.
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (lean_four (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t gl _ w cr d0 X1 Xf R0 R1 K Ser ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Tag m;lia) Sz (conj Lr Gl1) Gl2 Wb Wr Bc Cw D0)
   as (q & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold wordP,wordW. fold k m. replace (rt_w RT+u*(PK k+3)+t+PK k+(2*PK k+3)+5-(lin3h94_tail.tailSeedO o m+1)) with q by lia. exact M.
 - exact (Eq R _ HR).
Qed.
End lin3xu6_route.
