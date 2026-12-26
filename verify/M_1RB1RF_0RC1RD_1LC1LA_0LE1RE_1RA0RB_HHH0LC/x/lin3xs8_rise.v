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
From L3 Require Import lin3x07_fcap lin3e224_balance lin3e222_values lin3e9_unit lin3e223_return lin3e223_token lin3xs8_carry lin3xs8_full lin3xs8_cap lin3xs8_band lin3xs8_bal lin3e220_choice lin3e703_open lin3e703_balance lin3e224_rear lin3e222_child lin3e222_pair lin3e223_eight lin3e223_place lin3b1_jump lin3e9_ret lin3e703_shift lin3e38_k2 lin3e37_lean lin3e213_train lin3e20_asc lin3e20_zone lin3e502_date lin3e9_inv lin3r_round lin3w_wipe lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3e137_cnt lin3e224_class lin3e230_enter lin3e540_touch lin3e703_lift lin3e703_ascent lin3e92_inv lin3e35_kap lin3e38_cyc lin3r13_psi lin3t_round lin3e93_sweep.
Local Open Scope nat_scope.
(* lin3xs8: the arrival after the full fourth merge, with the wide child test.  Not a statement that the machine never halts. *)
Definition upperArrivalW n Fb Q out c :=
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 let j:=i+8 in let d:=S (S t) in
 carryWide ka j d /\
 (0<signedM ka (j+6) (2+S (S d)) (produced ka j d))%Z /\
 exists u x Y,carryData ka j d u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (p4 (upperP ka)<=2*Z.of_N Y)%Z /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=atDate ka Q)%Z /\
 c=upAt (upperP ka) (freeLeft n Fb Q) u x Y out.
Definition upWithW n q T c :=
 upperArrivalW n (Fb1R (S n)) (S q) (den (trailRuns (previousGaps (level n) q) T) 0inf) c.

Theorem rise_full n Q rear c :
 let ka:=level n in
 partialSpace n Q -> mergeFull ka (20+8*(Q+2)) (3+2*(Q+2)) ->
 pairSite n Q rear MergeFour c ->
 exists dst,c -[tm]->+ dst /\ upWithW n Q rear dst.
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
   destruct (full_ascend ka j d left out g K B Bound Data)
     as (Pos & v & y & T & Asc).
   eexists. split;[exact Asc|].
   pose proof (full_input ka j d K B) as H1.
   pose proof (carry_balance_w _ _ _ _ _ _ _ _ _ K (ordinary_gates _ _ _ K A) H1 C T) as D.
   fold g in D. unfold j,d,nextEight,twoExtra in D. rewrite (cycle_shift ka b u K A) in D.
   pose proof (proj1 T) as I. rewrite upperSize in D,I.
   unfold upWithW,upperArrivalW,freeLeft,atDate. fold ka Fb out.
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
