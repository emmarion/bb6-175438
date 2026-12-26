From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e308_gate lin3e368_origin lin3e36_res lin3e37_lean lin3e540_touch lin3e672_lean lin3e700_space lin3e703_shift lin3e705_gate lin3e710_exact lin3e712_rest lin3e716_rise lin3e787_pair lin3e787_stop lin3e83_law lin3e91_chain lin3e92_inv lin3e93_sweep lin3e96_ind lin3f01_enter lin3f01_site lin3f01_trail lin3r_rules lin3w41_rise lin3w41_walk lin3x07_fcap.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e672_lean lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e540_touch lin3e700_space lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e712_rest lin3e716_rise lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e787_pair lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e223_place lin3e308_gate lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e96_ind lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail lin3f01_enter lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex tailAt headFits.
From L3 Require Import lin3f01_site lin3e710_exact lin3e705_gate lin3e703_shift lin3e308_gate lin3x07_fcap lin3w41_rise lin3w41_walk lin3xs8_full lin3xs8_rise lin3xs8_walk lin3e93_sweep.
Local Open Scope nat_scope.
Theorem full_tail n q R z c T post :
 let k:=level n in let l:=Lres (S n) (Fb1R (S n)) in
 partialSpace n q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)) ->
 2*(18+4*q)+12<=cntA (S n) false ->
 upperArrivalW n (Fb1R (S n)) (S q) (denZ (upperP k) z R) c ->
 walks (upperP k) (atDate k (S q)) z R post T ->
 let g:=externalGap k q in
 (L6K k<=g)%N /\ (15*(Z.of_N g-4)=tokenPrice k q)%Z /\
 exists dst,c -[tm]->+ dst /\
 tailAt n l (tailPairs q) (tailBase k q) (tailWait q) g (runsZ (upperP k) post T) dst.
Proof.
 intros k l Room Lift Count Up W g.
 destruct (walk_full_gap n (Fb1R (S n)) q R z c T post Room Lift Up W) as (Pay & Ex & mid & Run & Ready).
 fold k g in Pay,Ex,Ready.
 split;[exact Pay|]. split;[exact Ex|].
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & _).
 fold k in K,J,E,I0,F.
 destruct (index_facts k (18+4*q) 4 I0) as (_ & A4 & X & Ei & Ea).
 destruct Lift as ((_ & _ & _ & _ & NoPay) & V & _).
 unfold readyWith in Ready. fold k in Ready.
 unfold tailPairs,tailBase,tailWait in *.
 replace (18+4*S q) with (18+4*q+4) in * by lia.
 set (h:=18+4*q+4) in *. set (a:=pairBase k false (18+4*q)+10) in *.
 set (t:=S (S (3+2*(q+2)))) in *.
 assert (Ea':trailIndex k h=a) by (unfold a;lia).
 rewrite Ea' in A4,X,Ei.
 assert (Ej:i0K k+(a-2)=20+8*(q+2)+6) by lia.
 assert (Exp:expOK (i0K k+(a-2)) (2+t)).
 { rewrite Ej. exact (valOKh_exp k K _ _ V). }
 assert (P160:(2^pK k<=160*Yq k (i0K k+(a-2)) (2+t))%Z).
 { rewrite Ej. pose proof (proj2 (merge_amount k (20+8*(q+2)+6) t K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq k (20+8*(q+2)+6) (2+t)) (2^pK k)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 assert (N:2*h+4<=cntA (S n) false) by (unfold h;lia).
 pose proof (head_slack n h a t ltac:(lia) ltac:(unfold t;lia) X N Exp P160) as Fits.
 assert (Price:(2^pK k<=1280*Yq k (i0K k+(a-2)) (2+t))%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)). lia. }
 destruct (finish_cross n l h a t g _ mid ltac:(lia) ltac:(unfold t;lia) X N Exp Price Fits Pay Ready)
   as (dst & Go & End).
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ Run Go) End).
Qed.
Theorem site_full_tail n q rear c z post Y T :
 let k:=level n in let l:=Lres (S n) (Fb1R (S n)) in
 partialSpace n q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)) ->
 2*(18+4*q)+12<=cntA (S n) false ->
 pairSite n q rear MergeFour c ->
 den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) z Y ->
 walks (upperP k) (atDate k (S q)) z Y post T ->
 let g:=externalGap k q in
 exists dst,c -[tm]->+ dst /\ (L6K k<=g)%N /\
 tailAt n l (tailPairs q) (tailBase k q) (tailWait q) g (runsZ (upperP k) post T) dst.
Proof.
 intros k l Room Lift Count Site Eq W g.
 destruct (rise_full n q rear c Room Lift Site) as (mid & Run & Up).
 unfold upWithW in Up. fold k in Up. rewrite Eq in Up.
 destruct (full_tail n q Y z mid T post Room Lift Count Up W) as (Pay & _ & dst & Go & End).
 exists dst. exact (conj (progress_trans _ _ _ _ Run Go) (conj Pay End)).
Qed.
