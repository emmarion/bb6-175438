From L3 Require lin3e106_ea lin3e109_num lin3e29_chain lin3e35_cst lin3e395_band lin3e395_join lin3e56_memo lin3e72_ind lin3e72_join lin3e761_count lin3e761_gap lin3e761_input lin3e761_tokens lin3e95_odd.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e29_chain lin3e56_memo lin3e35_cst lin3e72_ind lin3e72_join lin3e95_odd lin3e106_ea lin3e395_join lin3e395_band lin3e109_num.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque lp seqL lin3e35_kap.P0K lin3e65_const.aL.
From L3 Require Import lin3e761_count lin3e761_gap lin3e761_input lin3e761_tokens.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma width_parts m fb : Nat.even m=true ->
 let p:=lp (seqL m) in let v:=4^Z.of_nat p in
 initial_width m fb <=
 65536*16^Z.of_nat p+64*v+100*Z.of_nat p+256+
 32*4^Z.of_nat (2*p+3)+2*10^30*v^4.
Proof.
 intros H p v.
 set (l:=seqL m) in *. set (k:=S m).
 assert (Ho:Nat.odd k=true) by (unfold k;rewrite Nat.odd_succ;exact H).
 assert (Hm:(1<=k)%nat) by (unfold k;lia).
 pose proof (memo_seq_closed m) as HR. fold k l in HR.
 destruct (ro_basic k l Hm Ho HR) as
  (Pa & A & K & E & F & X & B & _ & _ & _ & Fit & _ & P & _).
 pose proof (ro_g k l Hm Ho HR) as T. pose proof (ro_h k l Hm Ho HR) as U.
 pose proof (gap_upper (k+2) _ ltac:(unfold k;lia) Fit) as L.
 destruct (input_bounds k l fb Hm Ho HR) as [G1 G2].
 destruct (spec_odd k l Hm Ho HR fb) as (_ & _ & _ & Size & _).
 pose proof (lin3e35_cst.cellsW_le (ZfO k l fb)) as Cells. rewrite Size in Cells.
 unfold initial_width,wakeCost. cbv zeta. fold k l p.
 fold p in Pa. assert (Pos:(1<=p)%nat) by (clear - Pa A;lia).
 match goal with |- context [lin3e29_chain.cntZ p ?key ?G ?g] =>
   pose proof (counter_upper p key G g Pos G1 G2) as C end.
 fold p in E,P,Cells. fold v in E. destruct (polynomial_bound _ _ _ v F X A B ltac:(lia)) as [J D].
 unfold WkGen. rewrite N_nat_Z. rewrite P in L|-*. fold p in L|-*.
 pose proof (lin3e35_cst.kapG_le 2 (2*p+3)) as Cap.
 clear - T U J D L Cells C Cap. unfold v in *. lia.
Qed.
