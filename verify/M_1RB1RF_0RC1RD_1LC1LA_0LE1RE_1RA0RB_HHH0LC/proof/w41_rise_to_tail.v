(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e222_to_e364_carry
 e224_to_e483_uniform e227_to_e335_child e252_to_e391_range e259_to_i38_budget e308_factor_to_test e33_to_e115_p10 e450_to_xi2_site e477_to_f03_head
 e491_to_e706_join e650_to_xv4_visit e702_to_xs8_enter e703_balance_to_balance e74_to_e196_spill e83_to_e89_tokj e89_to_e701_range.
From L3 Require lin3w41_walk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w41_rise.
Import lin3r_rules lin3e20_zone lin3e221_loop lin3e223_place lin3e526_path lin3e223_cycle lin3e227_relay lin3e368_origin lin3e96_ind lin3e222_child
 lin3e700_space lin3e137_cnt lin3e223_eight lin3e224_class lin3e91_chain lin3e230_enter lin3e540_touch lin3e703_open lin3e703_balance lin3b2_rle
 lin3e703_shift lin3e712_rest lin3e716_rise lin3e787_stop lin3e787_pair lin3x07_fcap.
Local Opaque previousGaps.
Theorem rise_lift n Q rear c :
 let ka:=level n in
 partialSpace n Q -> mergeLift ka (20+8*(Q+2)) (3+2*(Q+2)) ->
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
   destruct (ascend_full ka j d left out g K B Bound Data)
     as (Pos & v & y & T & Asc).
   eexists. split;[exact Asc|].
   pose proof (lift_input ka j d K B) as H1.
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
End lin3w41_rise.

Module lin3w41_tail.
Import List lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e672_lean lin3e540_touch lin3e712_rest lin3e716_rise lin3e37_lean lin3e137_cnt
 lin3e223_place lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e96_ind lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail
 lin3f01_enter lin3f01_site lin3e710_exact lin3e705_gate lin3e703_shift lin3e308_gate lin3x07_fcap lin3w41_rise lin3w41_walk lin3e93_sweep.
Local Opaque upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt
 headFits.
Theorem lift_tail n q R z c T post :
 let k:=level n in let l:=Lres (S n) (Fb1R (S n)) in
 partialSpace n q -> mergeLift k (20+8*(q+2)) (3+2*(q+2)) ->
 2*(18+4*q)+12<=cntA (S n) false ->
 upperArrival n (Fb1R (S n)) (S q) (denZ (upperP k) z R) c ->
 walks (upperP k) (atDate k (S q)) z R post T ->
 let g:=externalGap k q in
 (L6K k<=g)%N /\ (3*p4 (upperP k)<=Z.of_N g+2 /\ 15*(Z.of_N g-4)=tokenPrice k q)%Z /\
 exists dst,c -[tm]->+ dst /\
 tailAt n l (tailPairs q) (tailBase k q) (tailWait q) g (runsZ (upperP k) post T) dst.
Proof.
 intros k l Room Lift Count Up W g.
 destruct (walk_lift_gap n (Fb1R (S n)) q R z c T post Room Lift Up W) as (Pay & Ex & mid & Run & Ready).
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
 pose proof (head_slack n h a t ltac:(clear - A4 a;lia) ltac:(unfold t;(clear - A4 a;lia)) X N Exp P160) as Fits.
 assert (Price:(2^pK k<=1280*Yq k (i0K k+(a-2)) (2+t))%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(clear;lia) ltac:(unfold pK;(clear - k;lia))). lia. }
 destruct (finish_cross n l h a t g _ mid ltac:(clear - A4 a;lia) ltac:(unfold t;(clear - A4 a;lia)) X N Exp Price Fits Pay Ready)
   as (dst & Go & End).
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ Run Go) End).
Qed.
Theorem site_lift_tail n q rear c z post Y T :
 let k:=level n in let l:=Lres (S n) (Fb1R (S n)) in
 partialSpace n q -> mergeLift k (20+8*(q+2)) (3+2*(q+2)) ->
 2*(18+4*q)+12<=cntA (S n) false ->
 pairSite n q rear MergeFour c ->
 den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) z Y ->
 walks (upperP k) (atDate k (S q)) z Y post T ->
 let g:=externalGap k q in
 exists dst,c -[tm]->+ dst /\ (L6K k<=g)%N /\
 tailAt n l (tailPairs q) (tailBase k q) (tailWait q) g (runsZ (upperP k) post T) dst.
Proof.
 intros k l Room Lift Count Site Eq W g.
 destruct (rise_lift n q rear c Room Lift Site) as (mid & Run & Up).
 unfold upWith in Up. fold k in Up. rewrite Eq in Up.
 destruct (lift_tail n q Y z mid T post Room Lift Count Up W) as (Pay & _ & dst & Go & End).
 exists dst. exact (conj (progress_trans _ _ _ _ Run Go) (conj Pay End)).
Qed.
End lin3w41_tail.
