From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3d28_dd lin3d31_child lin3e0_fastphi lin3e105_skel lin3e108_l1 lin3e108_l1s lin3e111_int lin3e111_marg lin3e12_ret lin3e17_val lin3e20_zone lin3e331_unit lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e709_body lin3e709_render lin3e709_stage lin3e709_walk lin3e714_reserve lin3e93_sweep lin3f10_body lin3f10_cycle lin3f10_guard lin3f10_stage lin3f13_dead lin3h96_walk lin3i03_meter lin3v21_tight.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3f79_base lin3f11_walk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d28_dd lin3e12_ret lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require Import lin3f11_walk.
From L3 Require lin3v21_three lin3e111_marg lin3f14_child lin3f14_frozen lin3v16_word lin3e51_sweepv lin3f79_base lin3e105_skel.
From L3 Require Import lin3e37_lean lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require Import lin3xt6_core.
From L3 Require lin3v21_walk lin3f12_gap lin3h96_walk.
(* lin3xu6_core: ROUTE-FREE, for the registers of all routes (head digit x = 1: pinch, fold, line; x = 0: child).
   NEW CORE LEMMA lean_end_dead_any: a LEAN unit's death end in the closing SIX-gap (gl cells of it left, residue 2), then a DEAD train with any word w in range.
     Whatever side b the register arrives on, it leaves in KV with the head digit x and the word's residue; the size does not depend on the side once the walk's offset is counted (lean_two).
     x = 1 is lin3xm8_core.lean_end_dead / lin3xm9_core.lean_dead; x = 0 (the child) is new.
   lean_two: walk over the lean-headed trail + the above (CrossTwo).  lean_four: the same + the FROZEN WORD behind the train (CrossFour). *)
(* a dead train read from KV or KE with either head digit, the death end true: always KV *)
Lemma dead_v r k h q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k ->
 (64<=Y)%Z -> (r*(r+1)*(256*Y)<=2*p4 (q+(PK k-1)))%Z ->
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
 destruct (lin3v21_walk.rejoin_two r (p4 (PK k)) h q s _ ltac:(unfold rOK in R0;lia) ltac:(lia) ltac:(lia) ltac:(lia)
   F ltac:(exact (Z.le_trans _ _ _ Sc G1)) ltac:(lia)) as (a & E & Fa).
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
 (64<=Y)%Z -> (r*(r+1)*(256*Y)<=2*p4 (q+PK k))%Z ->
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
 x<=1 -> rOK r -> rOK (r+1) -> 3<=k -> 3*PK k+42<=w1 -> w1+PK k+12<=lin3e707_train.ceiling k ->
 (p4 (P0K k)<=Z.of_N gl<=Z.of_N (L6K k))%Z -> rN gl=2 ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z ->
 phaseX r k x b w1 d1 ->
 exists d2 d5,vend d1 true gl=Some d2 /\ vobj d2 (view k (OFull (w,[])))=Some d5 /\
  margin (r+1) (p4 (upperP k)) KV x (w1+PK k+5+sideS x b) (rN w) d5.
Proof.
 intros X01 R0 R1 K W64 Cw (Gl0 & Gl1) Gl2 (Wlo & Whi) Ph.
 destruct (large_scale k K) as (Big & B1 & B2).
 destruct (last_gap k K) as ((Gb1 & Gb2) & Gr).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (Sc:forall y,y<=w1+PK k+4 -> (BQ y<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in Cw. lia. }
 assert (Lk:forall y,w1+PK k<=y -> (r*(r+1)*(256*p4 (upperP k))<=2*p4 y)%Z).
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
 - destruct (end_r r (p4 (PK k)) KE 0 w1 d1 gl KV 0 (3+w1) R0 ltac:(lia) ltac:(lia) ltac:(discriminate) Ph ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2. destruct (FinV d2 _ eq_refl M2) as (d5 & E5 & Me). exists d2,d5. split;[exact E2|]. split;[exact E5|]. rewrite Nat.add_0_r. exact Me.
 - destruct (end_r r (p4 (PK k)) K1 1 w1 d1 gl KE 0 (3+w1) R0 ltac:(lia) ltac:(lia) ltac:(discriminate) Ph ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2. destruct (FinE d2 (3+w1) ltac:(lia) M2) as (d5 & E5 & Me). exists d2,d5. split;[exact E2|]. split;[exact E5|].
   replace (w1+PK k+5+1) with (3+w1+PK k+3) by lia. exact Me.
 - destruct (end_r r (p4 (PK k)) KE 1 w1 d1 gl KV 1 (3+w1) R0 ltac:(lia) ltac:(lia) ltac:(discriminate) Ph ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2. destruct (FinV d2 _ eq_refl M2) as (d5 & E5 & Me). exists d2,d5. split;[exact E2|]. split;[exact E5|]. rewrite Nat.add_0_r. exact Me.
 - destruct (end_r r (p4 (PK k)) K1 0 w1 d1 gl KE 1 (2+w1) R0 ltac:(lia) ltac:(lia) ltac:(discriminate) Ph ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
   rewrite Gl2 in M2. destruct (FinE d2 (2+w1) ltac:(lia) M2) as (d5 & E5 & Me). exists d2,d5. split;[exact E2|]. split;[exact E5|].
   replace (w1+PK k+5+0) with (2+w1+PK k+3) by lia. exact Me.
Qed.
(* the walk over the lean-headed trail in front of it: CROSSTWO's trail *)
Theorem lean_two r k x f w0 t u n gl os w d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> rOK (r+1) -> 3<=k ->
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
 assert (O2:offX x f u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),f;lia|lia]).
 destruct (series_walkX r k gl n _ u _ x X01 R0 K Ser f w0 d0 W0l ltac:(lia) D0) as (d1 & w1 & obj & len & Step & Ph & W0 & Eq).
 set (b:=lastSide f u) in *.
 assert (Os:offX x f u+sideS x b+x=2).
 { destruct x as [|[|x]];[|reflexivity|exfalso;clear -X01;lia]. pose proof (Xf eq_refl) as Ef. unfold b,lastSide. rewrite Ef. cbn [offX sideS]. unfold offM. destruct (Nat.even u);reflexivity. }
 destruct (lean_end_dead_any r k x b w1 d1 gl w X01 R0 R1 K ltac:(lia) ltac:(lia) Lr Gl2 Wb Ph) as (d2 & d5 & E2 & E5 & Me).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (StepB_trans _ _ _ _ _ _ _ (endB _ _ _ E2) (wordB _ _ _ _ E5))) as Run.
 eexists. do 2 eexists. exists d5. split;[exact Run|]. split;[|split;[exact Me|]].
 - lia.
 - intros R y HR. cbv beta. rewrite <-HR,lin3v21_three.end_obj,<-(Eq R). reflexivity.
Qed.
(* ... and the frozen word behind the train: CROSSFOUR's trail.  K1, head digit 1-x; the size does not depend on x *)
Theorem lean_four r k x f w0 t u n gl os w cr d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> rOK (r+1) -> 3<=k ->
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
 rewrite Wr in Me. destruct U as (U4 & Ub). destruct N as (N1 & Tb). destruct W0 as (W0l & W0h).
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
 { intros y Hy. exact (small_cost (P0K k) y ltac:(lia) ltac:(lia)). }
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (Bq q ltac:(lia)) as V0. pose proof (Bq (q-1+p) ltac:(lia)) as V1. pose proof (Bq (q+p) ltac:(lia)) as V2. pose proof (Bq (q+p+1) ltac:(lia)) as V3.
 assert (Fin:exists e q2,vitemV d5 (Bword (PK k) cr)=Some e /\ q2=q+p+1+x /\ margin (r+1) (p4 (upperP k)) K1 (1-x) q2 (rN (cr-bneed p)) e).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [Nat.sub].
   - destruct (lin3f14_frozen.frozen_word (r+1) (upperP k) (PK k) false q d5 cr R1
       ltac:(lia) ltac:(fold p;unfold p;lia) Q66 ltac:(fold p;lia) ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) Me) as (e & E & Mf).
     cbv zeta in Mf. fold p in Mf. exists e. eexists. split;[exact E|]. split;[|exact Mf]. lia.
   - destruct (lin3v16_word.frozen_dead (r+1) (upperP k) (PK k) false q d5 cr
       R1 ltac:(lia) ltac:(fold p;unfold p;lia) Q66 ltac:(fold p;lia)
       ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) Me) as (e & E & Mf).
     cbv zeta in Mf. fold p in Mf. exists e. eexists. split;[exact E|]. split;[|exact Mf]. lia. }
 destruct Fin as (e & q2 & E & Q2 & Mf).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (itemB _ _ _ E)) as Run.
 exists q2. do 2 eexists. exists e. split;[exact Run|]. split;[|split;[exact Mf|]].
 - lia.
 - intros R y HR. exact (Eq R _ HR).
Qed.
