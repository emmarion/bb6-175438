(* lin3xs6_z_i44_route: lin3i44_route WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i44_route. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e227_relay lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e395_band lin3e83_law lin3h05_origin lin3h94_tail lin3i03_fold lin3i03_lead lin3i39_tail lin3i44_pass lin3xs6_z_i44_pass lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e137_cnt lin3e223_cycle lin3e221_blocks lin3e368_origin lin3e36_res lin3e36_resK lin3e83_law lin3e35_kap.
From L3 Require Import lin3e227_relay lin3h05_origin lin3h94_tail lin3e223_cycle lin3i03_fold lin3i03_lead lin3i44_pass lin3xs6_z_i44_pass.
From L3 Require Import lin3i44_route.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem met_tail_entered o n Fb Q Rr c :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 fitsK ka (pairBase ka o k+10) ->
 ~enables ka j d -> (4*2^pK ka<=3840*Yq ka i (2+d))%Z ->
 4<=u ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists dst q c',c -[tm]->+ dst /\
  q+3=PK ka+7+u*(PK ka+3)+d /\ (c'=3 \/ (b=true /\ c'=5)) /\
  enteredM (lin3e395_band.initial_width m Fb) m b q c' Rr dst.
Proof.
 intros ka m k j d a u i b Ev Lc L Count F Bad Full U4 H.
 pose proof H as (Gt0 & _).
 destruct (lin3i39_tail.tail_oneO o n Fb Q Rr c L Count F Bad Full H) as (s & x & mid & Run1 & Gt & Cd & Tl).
 fold ka k d a in Tl.
 assert (Facts:firstIndex o k=i0K ka+a /\ 2*k+4<=cntA m o).
 { destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
   pose proof L as L'. apply correct_dateO in L'.
   unfold a,trailIndexO,pairBase,firstIndex,k,pairsO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (X & N).
 destruct (met_final_foldO o n Fb k a d _ Rr mid Ev Lc X N Tl) as (mid2 & Run2 & Fo).
 destruct (met_pass_frontO o n Fb k a d _ Rr mid2 Ev Lc Fo) as (mid3 & Run3 & Fr).
 destruct (met_pass_one _ o n Fb Q s x Rr mid3 Ev Lc L Count Gt Cd Bad Full U4 Fr) as (dst & q & c' & Run4 & Sz & Rc & En).
 exists dst,q,c'. split;[|exact (conj Sz (conj Rc En))].
 exact (evstep_progress_trans _ _ _ _ Run1 (progress_evstep_trans _ _ _ _ Run2 (evstep_trans _ _ _ _ Run3 Run4))).
Qed.
