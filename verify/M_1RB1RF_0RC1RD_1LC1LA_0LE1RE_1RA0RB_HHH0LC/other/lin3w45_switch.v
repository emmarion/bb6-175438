From BusyCoq Require Individual62.
From L3 Require lin3e15_psi lin3e17_abs lin3e17_val lin3e22_climb lin3e774_clock lin3e774_residue lin3e774_switch lin3e774_tail lin3v04_land.
From L3 Require Import lin3e15_psi lin3e17_abs lin3e22_climb.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e774_residue lin3e17_abs lin3e22_climb lin3e774_clock lin3e774_tail lin3v04_land lin3e774_switch.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Lemma switch_firstE p h w G :
 let Y:=aim w G+scale (S p) in
 digits p h (aim w G) -> (2<=h)%nat -> (h<p)%nat -> (3<=p)%nat -> 15*aim w G<8*scale p -> aim w G<0 ->
 okG w -> length w=p -> (1<=idx w)%N -> (6<=G)%N ->
 0<=Y -> slope p h (Z.to_N Y) -> entryOK (S p) (Z.to_N Y) -> 8*scale p<=15*Y -> Y+4<scale (S p) ->
 through h p p w G.
Proof.
 intros Y Dig H2 Hp P3 Fc Neg K Len I H Pos Sl En Lo Hi.
 pose proof (first_clock p (aim w G) Fc) as C.
 pose proof (far_enough _ _ _ _ _ _ Dig C ltac:(lia) Neg) as Gap.
 pose proof (proj1 Dig) as Size0.
 assert (Room:aim w G<= -(5*Z.of_nat p+8)) by (unfold marginSize in Gap;lia).
 destruct (switch_run p w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (narrow_firstE p h Y p Pos Sl En ltac:(lia) P3 Lo Hi) as (CL0 & u & Nu & Form).
 destruct (top_ok p ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit p w)%N) in *. set (W:=topWord p) in *.
 set (Yn:=Z.to_N Y) in *.
 assert (N0:(1<=p)%nat) by lia.
 assert (H6:(6<=g)%N) by (unfold g;lia).
 assert (A:Ev W-Z.of_N (g-2)=Z.of_N Yn) by (unfold Yn,Y;rewrite Z2N.id by lia;unfold aim in U;exact U).
 pose proof (absF_CLe p p Yn W g (Ev W) H6 A CL0) as Run.
 set (Zf:=ZF p p Yn) in *.
 assert (EvEq:absT (Ev W) g (dtsN p)=absT (Ev w+scale (S p)) G (dtsN p)).
 { destruct p as [|r];[lia|]. cbn [dtsN absT]. unfold aim in U. f_equal. lia. }
 pose proof (e17_absorb p W g _ _ _ false 0inf 0 0inf ltac:(lia) Ok LW IW Run)
   as (Kf & Lf & If0 & Vf & _).
 rewrite dtsN_length in Lf.
 exists u,Zf. split;[exact Nu|]. split;[exact Form|]. split;[exact Kf|].
 split;[exact Lf|]. split;[exact If0|]. split;[exact (eq_trans Vf EvEq)|].
 intros l c rr.
 destruct (e17_absorb p W g _ _ _ false l (3*N.to_nat (lowering p w)+c)%nat rr ltac:(lia) Ok LW IW Run)
    as (_ & _ & _ & _ & b & Cost & Path).
 exists b. split.
 - destruct p;[lia|]. cbn [dtsN absQ] in Cost |- *. unfold g in Cost. lia.
 - exact (evstep_trans _ _ _ _ (Jump l c _) Path).
Qed.
