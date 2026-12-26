From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker lin3e93_sweep lin3e82_word lin3e17_any lin3e15_psi lin3r20_round lin3s7_blk lin3e107_cfold lin3r19_jump lin3e9_unit lin3e190_merge lin3e191_boundary lin3e194_cut lin3e212_edge.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition evenF q := FE q tE.
Definition base q := (psi (evenF q) 0 - bias [] q tE)%Z.
Definition value q d := (d + base q)%Z.
Definition due q j h := (Z.of_N (usedFN (evenF q) j j) - Z.of_nat h)%Z.
Definition atMarker q j h d :=
 (1<=j<=maxSN (evenF q))%N /\
 (N.of_nat h < usedFN (evenF q) j 1)%N /\ due q j h = d.
Lemma base_range q : (-5*Z.of_nat q <= base q <= -2*Z.of_nat q)%Z.
Proof.
 pose proof (cells_fam (FE q tE) 0 (or_introl eq_refl) (N.le_0_l _)) as H.
 change (N.of_nat (cellsFN (FE q tE) 0) =
     baseF (FE q tE) + 0 + cellsW (blkN q 0))%N in H.
 pose proof (cellsW_le (blkN q 0)) as L. rewrite blkN_length in L.
 unfold base,evenF,psi,bias,normal. lia.
Qed.
Lemma expose q j h d : 1<=q -> atMarker q j h d ->
 exists W, Rep (KE,[],q,value q d) W (N.of_nat h) /\
 cl KE [] W = cellsFN (evenF q) j /\
 forall l n r, scene (evenF q) j l n h r = cfgK KE [] W l n ([S0]^^h *> r).
Proof.
 intros Q ([J T] & _ & D).
 assert (B:(j<LpN q)%N) by (change (j<=LpN q-1)%N in T;lia).
 set (W:=blkN q j).
 assert (L:length W=q) by apply blkN_length.
 assert (X:idx W=j) by (unfold idx,W; rewrite valW_blkN by exact B;lia).
 destruct (identify [] q tE W eq_refl (blk_okG _ _ B) L ltac:(lia) (or_introl eq_refl)) as (_ & _ & C & P).
 change (phiFN (evenF q) (idx W)=((2::[])++dg W++[0],tE)) in C.
 change (psi (evenF q) (idx W)=(Ew W+bias [] q tE)%Z) in P.
 rewrite X in C,P.
 pose proof (used_psi (evenF q) j j (or_introl eq_refl) T (N.le_refl _)) as A.
 rewrite N.sub_diag in A.
 exists W. split.
 - split;[intro E;rewrite E in L;cbn in L;lia|]. split;[exact L|]. split;[reflexivity|].
   unfold Eh, value,base. unfold due in D. change (hv []) with 0%Z. lia.
 - split.
   + unfold cellsFN. rewrite C. reflexivity.
   + intros l n r. unfold scene. rewrite C. reflexivity.
Qed.
Definition threshold q d := (d + psi (evenF q) 0)%Z.
Definition atJ q d := stopAt (evenF q) (threshold q d).
Definition atH q d := remGap (evenF q) (threshold q d).
Definition counter q d B := B - (cellsFN (evenF q) (atJ q d) + atH q d).
Definition point q d B l r :=
 scene (evenF q) (atJ q d) l (counter q d B) (atH q d) r.
Definition ready q d B :=
 atMarker q (atJ q d) (atH q d) d /\ atH q d<=3 /\
 mass (evenF q) (atJ q d) (counter q d B) (atH q d)=B.
Theorem canonical q d B W n g l r :
 (0<d)%Z -> data KE [] q (value q d) B W n g ->
 ready q d B /\ packet KE [] W l n g r -[tm]->* point q d B l r.
Proof.
 intros P A.
 destruct (discard KE [] q (value q d) B W n g l r ltac:(discriminate) A)
   as (s & m & b & K & S1 & E & M & R).
 set (F:=evenF q). change (famOK F) in K.
 change (s<=maxSN F)%N in S1. change (mass F s m b=B) in M.
 change (offset F s b=(value q d+bias [] q tE)%Z) in E.
 replace (value q d+bias [] q tE)%Z with (threshold q d) in E by
   (unfold value,base,threshold;ring).
 assert (U:(threshold q d<=psi F (maxSN F))%Z).
 { pose proof (lin3e194_cut.increasing F s _ K (N.le_refl _) S1). unfold offset in E. lia. }
 destruct (exact_stop _ _ K U) as (C & D & A1).
 set (j:=atJ q d). set (h:=atH q d).
 change (cutoff F j h (threshold q d)) in C.
 change (due q j h=deficit F (threshold q d)) in D.
 change (j=0 \/ (1<=j /\ N.of_nat h<usedFN F j 1))%N in A1.
 replace (deficit F (threshold q d)) with d in D by (unfold deficit,threshold,F;ring).
 split.
 - destruct C as (J & Y & ZC).
   assert (N0:(j<>0)%N).
   { intro Z0. rewrite Z0 in Y. unfold offset,threshold,F in Y. lia. }
   destruct A1 as [H|[H T]];[contradiction|].
   pose proof (single_limit F j K (conj H J)).
   split;[exact (conj (conj H J) (conj T D))|]. split;[unfold h in T;lia|].
   pose proof (cutoff_le F (threshold q d) j h s K (conj J (conj Y ZC)) ltac:(unfold offset in E;lia)).
   unfold counter. fold j h F. unfold mass in M |- *. unfold offset,psi in E,Y. lia.
 - eapply evstep_trans;[exact R|]. exact (land F j h _ s m b l r B K C S1 E M).
Qed.
From L3 Require Import lin3e82_tok.
Local Open Scope nat_scope.
Definition updated q d g := (4*value q d+4-Z.of_nat g-base (S q))%Z.
Definition carry B g := B+(6+g).
Definition guard q d g :=
 1<=q /\ 28*q+36<=g /\ (4*Z.of_nat q+8<=value q d)%Z /\
 (12*Z.of_nat (S q)<=4*value q d+4-Z.of_nat g)%Z.
Lemma first_mark q I k :
 (4*Z.of_nat q+8<=I)%Z -> 16*q+24<=k ->
 vmk (KE,[],q,I) (N.of_nat k) =
 Some (KE,[],S q,(4*I+4-Z.of_nat k)%Z).
Proof.
 intros A B. unfold vmk,lval. rewrite nat_N_Z. change (hv []) with 0%Z.
 destruct (bres_spec I) as (u & D & T).
 destruct (bres I) as [|[|[|[|t]]]];try lia;
 repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end; reflexivity.
Qed.
Theorem cross_mark q j h n d g l r :
 atMarker q j h d -> guard q d g ->
 let B:=carry (mass (evenF q) j n h) g in
 ready (S q) (updated q d g) B /\
 scene (evenF q) j l n h (mk6 *> [S0]^^g *> r) -[tm]->*
 point (S q) (updated q d g) B l r.
Proof.
 intros A (Q & G & U & H) B.
 destruct (expose q j h d Q A) as (W & R & C & E).
 set (k:=16*q+24). set (b:=g-k).
 destruct (vmkC_ok _ _ _ _ _ (first_mark q _ k U (le_n _)) R l n ([S0]^^b *> r))
  as (X & m & t & RX & P & L).
 destruct RX as (NE & LX & _ & V).
 change (Ew X - 0 * 4 ^ Z.of_nat (length X) =
    4*value q d+4-Z.of_nat k+Z.of_N m)%Z in V.
 change (t+cl KE [] X+N.to_nat m=n+cl KE [] W+N.to_nat (N.of_nat h)+(6+N.to_nat (N.of_nat k))) in L.
 rewrite C,!Nat2N.id in L.
 assert (F:k+b=g) by (unfold b,k;lia).
 assert (D:data KE [] (S q) (value (S q) (updated q d g)) B X t (N.to_nat m+b)).
 { split;[exact NE|]. split;[reflexivity|]. split;[exact LX|].
   split;[split;rewrite LX;unfold k in *;lia|]. split.
   - unfold updated,value in *. lia.
   - unfold full,B,carry,mass. lia. }
 assert (Y:(0<updated q d g)%Z) by (pose proof (base_range (S q));unfold updated;lia).
 destruct (canonical _ _ _ _ _ _ l r Y D) as [K J].
 split;[exact K|]. rewrite E. rewrite <- F at 1. rewrite zsplit.
 rewrite !Nat2N.id in P. unfold packet in J. rewrite zsplit in J.
 eapply evstep_trans;[exact P|exact J].
Qed.
