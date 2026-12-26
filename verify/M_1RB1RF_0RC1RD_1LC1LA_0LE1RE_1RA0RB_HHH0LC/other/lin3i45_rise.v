From BusyCoq Require TM.
From L3 Require lin3d31_orbit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e221_loop lin3e223_place lin3e526_path lin3e223_cycle lin3e227_relay lin3e368_origin lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e222_child lin3e700_space lin3e137_cnt lin3e223_eight lin3e224_class lin3e91_chain lin3e230_enter lin3e540_touch lin3e703_open lin3e703_balance lin3b2_rle lin3e703_shift lin3e712_rest lin3e716_rise lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque previousGaps.
From L3 Require Import lin3i45_ascent.
Local Open Scope nat_scope.
Theorem rise_wide n Q rear c :
 let ka:=level n in
 partialSpace n Q -> wideLift ka (20+8*(Q+2)) (3+2*(Q+2)) ->
 pairSite n Q rear MergeFour c ->
 exists dst,c -[tm]->+ dst /\ upWith n Q rear dst.
Proof.
 intros ka (L & Count & F) B (A & s & m & C & _ & Bound & Data & Eq).
 fold ka in L,F,A,C,Bound,Data,Eq. assert (K:3<=ka) by (unfold ka,level;lia).
 set (Fb:=Fb1R (S n)) in *.
 set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
 set (b:=i+8) in *. set (u:=S (S t)) in *.
 set (out:=den (trailRuns (previousGaps ka Q) rear) 0inf) in *.
 assert (E:firstIndex false k=nextEight b) by (unfold firstIndex,k,origin,nextEight,b,i;lia).
 rewrite E in Bound,Data,Eq.
 replace (20+8*(Q+2)) with (nextEight b) in B by (unfold nextEight,b,i;lia).
 replace (3+2*(Q+2)) with (twoExtra u) in B,Bound,Data,Eq by (unfold twoExtra,u,t;lia).
 subst c.
   set (j:=nextEight b) in *. set (d:=twoExtra u) in *.
   set (g:=newGap ka j d s m) in *.
   set (left:=restAt ka false (cntA (S n) false) (fourMore k) (Lres (S n) Fb)).
   destruct (ascend_wide ka j d left out g K B Bound Data)
     as (Pos & v & y & T & Asc).
   eexists. split;[exact Asc|].
   pose proof (wide_input ka j d K B) as H1.
   pose proof (carry_balance _ _ _ _ _ _ _ _ _ K (ordinary_gates _ _ _ K A) H1 C T) as D.
   fold g in D. unfold j,d,nextEight,twoExtra in D. rewrite (cycle_shift ka b u K A) in D.
   pose proof (proj1 T) as I. rewrite upperSize in D,I.
   unfold upWith,upperArrival,freeLeft,atDate. fold ka Fb out.
   rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_trans _ _ _ L (Nat.le_succ_diag_r Q))).
   replace (20+8*S Q) with b by (unfold b,i;lia).
   replace (3+2*S Q) with u by (unfold u,t;lia).
   replace (18+4*S Q) with (fourMore k) by (unfold fourMore,k;lia).
   split;[exact H1|]. split;[exact Pos|].
   exists v,y,(N.of_nat (afterChild ka g)).
   refine (conj T (conj I (conj _ (conj _ _)))).
   - rewrite nat_N_Z. exact Bound.
   - rewrite nat_N_Z. exact D.
   - unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
Qed.
