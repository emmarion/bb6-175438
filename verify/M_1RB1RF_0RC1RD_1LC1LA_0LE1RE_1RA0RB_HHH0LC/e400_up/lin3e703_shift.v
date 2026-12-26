From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_orbit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e502_date lin3e526_path lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e222_child lin3e700_space lin3e137_cnt lin3e222_pair lin3e223_eight lin3e9_unit lin3e224_class lin3e220_choice lin3e230_enter lin3e540_touch lin3e703_lift lin3e703_open lin3e703_ascent lin3e703_balance lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition upperArrival n Fb Q out c :=
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 let j:=i+8 in let d:=S (S t) in
 carryGates ka j d /\
 (0<signedM ka (j+6) (2+S (S d)) (produced ka j d))%Z /\
 exists u x Y,carryData ka j d u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (p4 (upperP ka)<=2*Z.of_N Y)%Z /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=atDate ka Q)%Z /\
 c=upAt (upperP ka) (freeLeft n Fb Q) u x Y out.
Theorem shift_lower n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=20+8*Q+8 in let u:=S (S (3+2*Q)) in
 partialSpace n Q -> canLift ka (20+8*(Q+2)) (3+2*(Q+2)) -> gates ka b u -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeft n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 upperArrival n Fb (S Q) (denZ (upperP ka) z Rt) dst.
Proof.
 intros ka b u (L & Count & F) B A C G V Gap.
 fold ka in L,F. assert (K:3<=ka) by (unfold ka,level;lia).
 set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
   assert (H:i0K ka+4<=firstIndex false k).
   { apply correct_date in L. unfold firstIndex,origin,k,i0K.
     pose proof (Nat.Div0.mul_div_le ka 2). lia. }
   assert (Id:relayIndex false k i) by (unfold relayIndex,i,firstIndex,k,origin;lia).
   replace (20+8*(Q+2)) with (nextEight b) in B by (unfold nextEight,b,i;lia).
   replace (3+2*(Q+2)) with (twoExtra u) in B by (unfold twoExtra,u,t;lia).
   unfold freeLeft. fold ka i t k.
   rewrite (proj2 (Nat.ltb_ge _ _) L).
   destruct (lift_exact n false k _ b u (Lres (S n) Fb) r s m ts Bs _
     H ltac:(unfold relayIndex in Id;unfold b;lia) Count F (le_n _) A (proj1 B) C V G Gap)
     as (Bound & Data & Run).
   set (j:=nextEight b) in *. set (d:=twoExtra u) in *.
   set (g:=newGap ka j d s m) in *.
   set (left:=restAt ka false (cntA (S n) false) (fourMore k) (Lres (S n) Fb)).
   destruct (ascend_lower ka j d left (denZ (upperP ka) z Rt) g K B Bound Data)
     as (Pos & v & y & T & Asc).
   eexists. split;[exact (progress_trans _ _ _ _ Run Asc)|].
   pose proof (carry_input ka j d K B) as H1.
   pose proof (carry_balance _ _ _ _ _ _ _ _ _ K (ordinary_gates _ _ _ K A) H1 C T) as D.
   fold g in D. unfold j,d,nextEight,twoExtra in D. rewrite (cycle_shift ka b u K A) in D.
   pose proof (proj1 T) as I. rewrite upperSize in D,I.
   unfold upperArrival,freeLeft,atDate. fold ka.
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
