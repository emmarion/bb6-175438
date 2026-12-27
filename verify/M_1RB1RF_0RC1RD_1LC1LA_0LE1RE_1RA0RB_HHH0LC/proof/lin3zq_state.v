From L3 Require Import b2_to_e25_far2 c1_to_e25_sim d0_to_e12_ret e101_to_e121_lev e105_to_e107_skel e111_to_e612_bound e115_to_e362_gate
 e17_to_f74_low e26_to_e485_digits e331_pack_to_pack e33_to_e115_p10 e36_to_e78_old e477_to_f03_head e48_to_e88_norm e491_to_e706_join
 e4_to_scout1_wlift e51_to_e111_item e51_to_e93_frz e52_to_e53_q3 e74_to_e196_spill e74_to_e84_seq e79_to_e455_front e82_to_e456_cap e83_to_e89_tokj
 e84_to_zq_form e87_to_e608_exact e89_to_e701_range e92_to_e509_factor e93_to_e612_life f02_to_zq_fold z04_to_z09_start.
(* A test on a state of the engine: it has the form of level 4's row at chunk 440, and the remainder at its right can be folded.
   If the test says true, the run up to that state gives the opening of level 5: no digit is written and no later move is run. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3b2_sim lin3z04_num4 lin3e9_inv lin3e35_kap lin3e36_res lin3e93_sweep lin3e108_l1s lin3e123_chk
 lin3e221_loop lin3e368_origin lin3e705_end lin3f07_parent lin3zq_left.
Import lin3r_rules lin3r_round lin3b2_rle lin3b2_sim lin3s11_tape lin3s14_ltape lin3z04_num4 lin3z09_start lin3e9_inv lin3e9_ret lin3e20_asc
 lin3e35_kap lin3e36_res lin3e36_resK lin3e37_lean lin3e83_law lin3e92_inv lin3e92_crossz lin3e84_seq lin3e96_ind lin3e93_sweep lin3e108_l1s
 lin3e111_item lin3e105_skel lin3e130_cy lin3e112_cls lin3e112_join lin3e123_tg lin3e123_chk lin3e131_fz lin3e137_cnt lin3e201_apply lin3e221_loop
 lin3e221_blocks lin3e331_pack lin3e331_read lin3e331_unit lin3e51_sweepv lin3e51_vseg lin3e368_origin lin3e705_end lin3e706_join lin3e706_single
 lin3e107_cfold lin3f01_trail lin3f02_child lin3f02_last lin3f07_parent lin3s14_lmove lin3zq_tail lin3zq_fold lin3zq_read lin3zq_left lin3zq_form.
From Coq Require Import List Arith NArith ZArith Bool Lia.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation tm := lin3r_rules.tm.
Local Notation p4 := lin3e93_sweep.p4.
(* from the row in the middle of level n + 4 to the opening of the next level; the fold is found only when the join is there *)
Theorem row_opens_fold n Fb h a t g R src c (Q : nat -> sst -> Prop) :
 let m:=S n in let k:=level n in let i:=i0K k+(a-2) in
 Nat.even m=false -> leftCount m=1 -> 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 expOK i (2+t) -> (2^pK k<=160*Yq k i (2+t))%Z -> (L6K k<=g)%N -> src -[tm]->* c ->
 TrL k a t g [] R (restAt k false (cntA m false) h (Lres m Fb)) c ->
 (forall c2,atChild m Fb (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) c2 ->
   exists len st,rest_ok m Fb (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) len st /\ Q len st) ->
 exists len st,opened m Fb (spare m Fb len st) (endTail st) src /\ Q len st.
Proof.
 intros m k i E L A T X N Ex Y G Pre Start Rest.
 assert (Y2:(2^pK k<=1280*Yq k i (2+t))%Z) by (pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia));lia).
 destruct (finish_cross n (Lres m Fb) h a t g R c A T X N Ex Y2 (head_slack n h a t A T X N Ex Y) G Start) as (c1 & R1 & T1).
 destruct (tail_child n Fb h a t g R c1 E L X N T1) as (c2 & R2 & At).
 destruct (Rest c2 At) as (len & st & Ok & HQ).
 exists len,st. split;[|exact HQ].
 exact (child_opens m Fb _ _ _ src c2 len st E (evstep_trans _ _ _ _ Pre (evstep_trans _ _ _ _ R1 (progress_evstep _ _ _ R2))) At Ok).
Qed.
(* the left list *)
Fixpoint readB (n : nat) (U : list run) : option (list N * list run) := match n with O => Some ([],U) | S n' =>
 match U with
 | (S0,a)::(S1,b)::(S0,c)::(S1,X)::U' => if ((a=?1)%N && (b=?2)%N && (c=?1)%N)%bool then
   match readB n' U' with Some (Bs,W) => Some (X::Bs,W) | None => None end else None
 | _ => None end end.
Lemma readB_ok n : forall U Bs W,readB n U=Some (Bs,W) -> den U 0inf=ls (den W 0inf) (btoks Bs).
Proof.
 induction n as [|n IH];intros U Bs W H;[injection H as <- <-;reflexivity|]. cbn [readB] in H.
 destruct U as [|[[] a] [|[[] b] [|[[] c] [|[[] X] U]]]];try discriminate H.
 destruct (N.eqb_spec a 1) as [->|];[|discriminate H]. destruct (N.eqb_spec b 2) as [->|];[|discriminate H].
 destruct (N.eqb_spec c 1) as [->|];[|discriminate H]. cbn [andb] in H.
 destruct (readB n U) as [[Bs1 W1]|] eqn:E;[|discriminate H]. injection H as <- <-.
 cbn [den btoks flat_map app ls]. rewrite (IH _ _ _ E). reflexivity.
Qed.
Definition runb (x y : run) : bool := match x,y with (S0,n),(S0,m) | (S1,n),(S1,m) => (n=?m)%N | _,_ => false end.
Lemma runb_ok x y : runb x y=true -> x=y.
Proof. destruct x as [[] n],y as [[] m];cbn;intro H;try discriminate;apply N.eqb_eq in H;subst;reflexivity. Qed.
Fixpoint lisb {A} (e : A -> A -> bool) (l m : list A) : bool :=
 match l,m with [],[] => true | x::l,y::m => if e x y then lisb e l m else false | _,_ => false end.
Lemma lisb_ok {A} (e : A -> A -> bool) (H : forall x y,e x y=true -> x=y) l : forall m,lisb e l m=true -> l=m.
Proof. induction l as [|x l IH];intros [|y m];cbn;try discriminate;[reflexivity|]. destruct (e x y) eqn:E;[|discriminate]. intro K. rewrite (H _ _ E),(IH _ K). reflexivity. Qed.
(* e marks of earlier rows, then the 87 numbers of the row, then the 43 chunks *)
Definition form4 (e : nat) (x : lscfg) : option (N * list titem) :=
 match x with
 | (((C,U,S1,(S0,a)::V),Z),[]) => match readB (e+87) U with
   | Some (Bs,W) => if (lisb runb W (endRuns4 43) && lisb N.eqb (skipn e Bs) (blocks 4 442 86) && forallb (fun X=>(2<=?X)%N) (firstn e Bs) && (2<=?a)%N)%bool
     then Some (opens (firstn e Bs) (a-2)%N (map TRun V++Z)) else None
   | None => None end
 | _ => None end.
Lemma fit440 : fitsK 4 482.
Proof. unfold fitsK. assert (P:Z.of_nat (PbK 4)=1960%Z) by (vm_compute;reflexivity). change (i0K 4) with 4. lia. Qed.
Lemma low442 : valOKh 4 442 87.
Proof. unfold valOKh. change (lin3e35_wok.hK 4) with 9. lia. Qed.
Lemma cap442 : (capK 4<=tokJ 4 442 87)%Z.
Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Theorem form4_ok e x Gx Z' : form4 e x=Some (Gx,Z') ->
 TrL 4 440 86 Gx [] (matI Z') (restAt 4 false (cntA 1 false) 222 (Lres 1 Fb4)) (sdenL x).
Proof.
 destruct x as [[[[[q U] s] V] Z] ZL]. unfold form4.
 destruct q;try discriminate. destruct s;try discriminate. destruct V as [|[[] a] V];try discriminate. destruct ZL;try discriminate.
 destruct (readB (e+87) U) as [[Bs W]|] eqn:B;[|discriminate].
 destruct (lisb runb W (endRuns4 43)) eqn:E1;[|discriminate]. destruct (lisb N.eqb (skipn e Bs) (blocks 4 442 86)) eqn:E2;[|discriminate].
 destruct (forallb _ (firstn e Bs)) eqn:E3;[|discriminate]. destruct (N.leb_spec 2 a) as [A|];[|discriminate]. cbn [andb].
 intro O. injection O as O. apply opens_ok in O. apply readB_ok in B.
 apply (lisb_ok _ runb_ok) in E1. apply (lisb_ok _ (fun x y => proj1 (N.eqb_eq x y))) in E2. subst W.
 change 43 with (487-2*222) in B. rewrite rest_runs in B by lia.
 pose proof (row_form 4 482 440 86 Gx (matI Z') (restAt 4 false (cntA 1 false) 222 (Lres 1 Fb4)) (firstn e Bs) a (V++matI Z)
   ltac:(lia) fit440 ltac:(lia) ltac:(lia) low442 cap442) as T.
 change (i0K 4+(440-2)) with 442 in T. rewrite <-E2,firstn_skipn in T.
 assert (K:sdenL (((C,U,S1,(S0,a)::V),Z),[])=Walk (restAt 4 false (cntA 1 false) 222 (Lres 1 Fb4)) Bs a (V++matI Z)).
 { rewrite sdenL_eq. unfold Walk. cbn [matL den]. rewrite <-B,den_app. reflexivity. }
 assert (G2:ge2 (firstn e Bs)).
 { unfold ge2. apply Forall_forall. intros X H. rewrite forallb_forall in E3. apply N.leb_le. exact (E3 X H). }
 rewrite matI_TRun in O. specialize (T G2 A O). rewrite <-K in T. exact T.
Qed.
(* the remainder at the right: the trains the laws leave, their last gaps, and what the reader finds on the tape *)
Local Notation plan4 := (finalPlan 0 222).
Local Notation g24 Gx := (trlG 4 Gx plan4).
Definition m34 : N := Z.to_N (tokJ 4 484 3-2).
Definition boxM (g : N) : itb := JMc (N.to_nat (g mod 4)) (Z.of_N (N.log2 g)) (Z.of_N (N.size g)).
Record rest4 := { a_new : list kob; a_gaps : list N; a_old : list kob; a_last : list seg }.
Definition new4 (Gx : N) : option (list kob*list N) := pack 4 [] (trlO 4 442 86 Gx [] plan4).
Definition rest_with (ks : list kob) (post : list N) (p : option (list kob*list seg)) : option rest4 :=
 match p with Some (os,l) => Some (Build_rest4 ks post os l) | None => None end.
Definition rest_of (q : option (list kob*list N)) (p : option (list kob*list seg)) : option rest4 :=
 match q with Some (ks,post) => rest_with ks post p | None => None end.
Definition read4 (fuel : nat) (ps : list nat) (Gx : N) (Z' : list titem) : option rest4 := rest_of (new4 Gx) (parse fuel ps Z' [] false).
Definition its4 (r : rest4) : list item := letters (a_new r)++map XM (a_gaps r)++letters (a_old r).
Definition boxes4 (r : rest4) : list itb := map boxO (a_new r)++map boxM (a_gaps r)++map boxO (a_old r).
Lemma marks_items gs r : trailR gs r=itemsV (map XM gs) r.
Proof. induction gs as [|g gs IH];[reflexivity|]. cbn [trailR map itemsV]. rewrite IH. reflexivity. Qed.
Lemma right4 : nnL 1=482.
Proof. unfold nnL. cbn [Nat.even]. rewrite <-lin3e81_rec.lv4c_eq. vm_compute. reflexivity. Qed.
Lemma lead4 g : lead (2+2) 482 2 g=[m34;g].
Proof. reflexivity. Qed.
Lemma two_marks a b its (r r' : side) : r=itemsV its r' -> trailR [a;b] r=itemsV (XM a::XM b::its) r'.
Proof. intros ->. reflexivity. Qed.
Lemma rear_named k i g R : k=4 -> i=442 -> runsL k (trlO k i 86 g [] (finalPlan 0 222)) R=runsL 4 (trlO 4 442 86 g [] plan4) R.
Proof. intros -> ->. reflexivity. Qed.
Lemma rear4 g R : rearRuns 0 222 440 86 g R=runsL 4 (trlO 4 442 86 g [] plan4) R.
Proof. exact (rear_named (level 0) (i0K (level 0)+(440-2)) g R eq_refl eq_refl). Qed.
Local Opaque trlO finalPlan runsL den matI tokJ parse.
Lemma read4_ok fuel ps Gx Z' r : read4 fuel ps Gx Z'=Some r ->
 incoming 1 2 (g24 Gx) (rearRuns 0 222 440 86 Gx (matI Z')) 0inf=itemsV (XM m34::XM (g24 Gx)::its4 r++[XO (OA (expand (a_last r)) 0)]) 0inf.
Proof.
 unfold read4. destruct (new4 Gx) as [[ks post]|] eqn:P;[|discriminate]. destruct (parse fuel ps Z' [] false) as [[os l]|] eqn:Q;[|discriminate].
 cbn [rest_of rest_with]. intro H. injection H as <-. unfold its4. cbn [a_new a_gaps a_old a_last].
 apply parse_ok in Q. unfold front,result,denI in Q. change (den (matI Z') 0inf=itemsV (letters os++[XO (OA (expand l) 0)]) 0inf) in Q.
 pose proof (pack_ok 4 _ [] ks post (matI Z') P) as K. rewrite Q in K.
 rewrite (marks_items post) in K. rewrite <-!app_assoc. rewrite <-(itemsV_app (map XM post)) in K. rewrite <-(itemsV_app (letters ks)) in K.
 unfold incoming. rewrite right4,lead4,rear4. apply two_marks. cbn [trailR] in K. rewrite K. reflexivity.
Qed.
Local Transparent trlO finalPlan runsL den matI tokJ parse.
Definition fzb (x : itb) : bool := match x with JOc (OBb p _ _ _) => existsb (fzbN p) (seq 1 14) | _ => true end.
Lemma fzb_ok x : fzb x=true -> fzI x.
Proof.
 destruct x as [[| |]|];try exact (fun _ => I). cbn [fzb fzI fzX]. intro H. apply existsb_exists in H as (k & _ & E). exact (fzbN_ok _ _ E).
Qed.
Definition test4 (P : N) (r : rest4) : bool :=
 (forallb posO (a_new r) && forallb (N.ltb 0) (a_gaps r) && forallb posO (a_old r) && forallb posS (a_last r) &&
  forallb fzb (boxes4 r) && cfull4 K1 1 3924 399507454 (boxes4 r) (map boxS (a_last r)) (KV,0,P,268435456%Z) && (27501<=?P)%N)%bool.
Lemma gaps_boxes gs : forallb (N.ltb 0) gs=true -> Forall2 inItB (map XM gs) (map toIt (map boxM gs)).
Proof. induction gs as [|g gs IH];[constructor|]. cbn [forallb map]. intro H. apply andb_prop in H as [A B]. constructor;[exact (box_num g A)|exact (IH B)]. Qed.
Lemma sizes4 : qE 1=3923 /\ t0 1<=3923.
Proof.
 pose proof lin3e84_i2.lp2_eq as L.
 split;[lia|]. unfold t0. rewrite lp_S,L. lia.
Qed.
Lemma marks4 : rN m34=1 /\ (87*p4 3920-8<=4*Z.of_N m34)%Z /\ (Z.of_N m34<=64*p4 3920)%Z.
Proof.
 assert (C:((rN m34=?1)%nat && (87*p4 3920-8<=?4*Z.of_N m34)%Z && (Z.of_N m34<=?64*p4 3920)%Z)%bool=true) by (vm_cast_no_check (eq_refl true)).
 apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2]. apply Nat.eqb_eq in C1. apply Z.leb_le in C2,C3. exact (conj C1 (conj C2 C3)).
Qed.
Lemma trlG_last ms : forall g,trlG 4 g ms=L6K 4 \/ ms=[].
Proof. induction ms as [|m ms IH];intro g;[right;reflexivity|left]. cbn [trlG]. destruct (IH (L6K 4)) as [E|E];[exact E|rewrite E;reflexivity]. Qed.
Lemma plan_len : length plan4=21.
Proof. vm_cast_no_check (eq_refl 21). Qed.
Lemma gap24 Gx : g24 Gx=L6K 4.
Proof. destruct (trlG_last plan4 Gx) as [E|E];[exact E|]. pose proof plan_len as L. rewrite E in L. discriminate L. Qed.
Lemma six4 : rN (L6K 4)=2 /\ (Z.of_N (L6K 4)=8*p4 3920-2)%Z.
Proof.
 assert (C:((rN (L6K 4)=?2)%nat && (Z.of_N (L6K 4)=?8*p4 3920-2)%Z)%bool=true) by (vm_cast_no_check (eq_refl true)).
 apply andb_prop in C as [C1 C2]. split;[apply Nat.eqb_eq;exact C1|apply Z.eqb_eq;exact C2].
Qed.
Lemma big4 : (p4 (3923-1)=16*p4 3920)%Z /\ (2^40<=p4 3920)%Z.
Proof. split;[apply Z.eqb_eq|apply Z.leb_le];vm_cast_no_check (eq_refl true). Qed.
(* what the fold gives besides rest_ok: a lower bound on the room, and the exact sweep (for its length and its residue) *)
Definition swept (P : N) (r : rest4) (len : nat) (st : sst) : Prop :=
 (exists rho cc,(268435456<=cc)%Z /\ fitsT st ((KV,0,N.to_nat P,rho),cc)) /\
 (1024*p4 (N.to_nat P-21)<=Z.of_nat (spare 1 Fb4 len st))%Z /\
 exists g',(Z.of_N g'<=2*p4 (N.to_nat P))%Z /\ len=ilen (XM m34::XM (L6K 4)::its4 r++[XO (OA (expand (a_last r)) g')]) /\
  vsweepY (scE 1 Fb4) (XM m34::XM (L6K 4)::its4 r++[XO (OA (expand (a_last r)) g')])=Some st.
Theorem rest4_ok fuel ps Gx Z' r P c : read4 fuel ps Gx Z'=Some r -> test4 P r=true ->
 atChild 1 Fb4 2 (g24 Gx) (rearRuns 0 222 440 86 Gx (matI Z')) c ->
 exists len st,rest_ok 1 Fb4 2 (g24 Gx) (rearRuns 0 222 440 86 Gx (matI Z')) len st /\ swept P r len st.
Proof.
 intros H T A. apply read4_ok in H. unfold test4 in T.
 apply andb_prop in T as [T T7]. apply andb_prop in T as [T T6]. apply andb_prop in T as [T T5]. apply andb_prop in T as [T T4].
 apply andb_prop in T as [T T3]. apply andb_prop in T as [T1 T2]. apply N.leb_le in T7.
 destruct sizes4 as (S1 & S2). destruct marks4 as (M1 & M2 & M3). destruct six4 as (X1 & X2). destruct big4 as (B1 & B2).
 rewrite gap24 in H at 2.
 enough (X:exists len st rho cc,((268435456<=cc)%Z /\ fitsT st ((KV,0,N.to_nat P,rho),cc)) /\ rest_ok 1 Fb4 2 (g24 Gx) (rearRuns 0 222 440 86 Gx (matI Z')) len st /\
  (1024*p4 (N.to_nat P-21)<=Z.of_nat (spare 1 Fb4 len st))%Z /\
  exists g',(Z.of_N g'<=2*p4 (N.to_nat P))%Z /\ len=ilen (XM m34::XM (L6K 4)::its4 r++[XO (OA (expand (a_last r)) g')]) /\
   vsweepY (scE 1 Fb4) (XM m34::XM (L6K 4)::its4 r++[XO (OA (expand (a_last r)) g')])=Some st).
 { destruct X as (len & st & rho & cc & X0 & X3 & X4 & X5). exists len,st. split;[exact X3|]. split;[exists rho,cc;exact X0|]. exact (conj X4 X5). }
 apply (odd_fold 1 Fb4 2 (g24 Gx) (rearRuns 0 222 440 86 Gx (matI Z')) c (p4 3920) m34 (L6K 4) (boxes4 r) (map boxS (a_last r)) (its4 r) (expand (a_last r)) 0 0 P eq_refl A H).
 - rewrite S1. lia.
 - rewrite S1. exact B1.
 - exact B2.
 - exact M1.
 - exact X1.
 - exact M2.
 - exact M3.
 - exact X2.
 - rewrite S1. exact T6.
 - apply Forall_forall. intros x I. apply fzb_ok. exact (proj1 (forallb_forall _ _) T5 x I).
 - unfold its4,boxes4. rewrite !map_app. apply Forall2_app;[exact (box_items _ T1)|]. apply Forall2_app;[exact (gaps_boxes _ T2)|exact (box_items _ T3)].
 - exact (box_segs _ T4).
 - rewrite S1. lia.
 - lia.
Qed.
(* the test, and what it gives *)
Definition when {A} (o : option A) (f : A -> bool) : bool := match o with Some a => f a | None => false end.
Lemma when_ok {A} (o : option A) f : when o f=true -> exists a,o=Some a /\ f a=true.
Proof. destruct o as [a|];[|discriminate]. intro H. exists a. exact (conj eq_refl H). Qed.
(* more : what else is asked of the reading (lin3zq_rest: the length and the class of the remainder) *)
Definition state_test (more : rest4 -> bool) (e fuel : nat) (ps : list nat) (P : N) (x : lscfg) : bool :=
 when (form4 e x) (fun g => ((L6K 4<=?fst g)%N && when (read4 fuel ps (fst g) (snd g)) (fun r => (test4 P r && more r)%bool))%bool).
Lemma price442 : (2^pK 4<=160*Yq 4 442 88)%Z.
Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Lemma fold_named k i s w Gx R src c (Q : nat -> sst -> Prop) : k=level 0 -> i=i0K k+(440-2) -> s=tailSeed 1+1 -> w=2+86 ->
 leftCount 1=1 -> 2*222+4<=cntA 1 false -> expOK i w -> (2^pK k<=160*Yq k i w)%Z -> (L6K k<=Gx)%N -> src -[tm]->* c ->
 TrL k 440 86 Gx [] R (restAt k false (cntA 1 false) 222 (Lres 1 Fb4)) c ->
 (forall c2,atChild 1 Fb4 s (trlG k Gx plan4) (rearRuns 0 222 440 86 Gx R) c2 ->
   exists len st,rest_ok 1 Fb4 s (trlG k Gx plan4) (rearRuns 0 222 440 86 Gx R) len st /\ Q len st) ->
 exists len st,opened 1 Fb4 (spare 1 Fb4 len st) (endTail st) src /\ Q len st.
Proof.
 intros -> -> -> -> L N X Y G Pre T F.
 exact (row_opens_fold 0 Fb4 222 440 86 Gx R src c Q eq_refl L (proj1 (Nat.leb_le 4 440) eq_refl) (proj1 (Nat.leb_le 1 86) eq_refl) eq_refl N X Y G Pre T F).
Qed.
Lemma state_parts more e fuel ps P x : state_test more e fuel ps P x=true ->
 exists Gx Z' r,form4 e x=Some (Gx,Z') /\ (L6K 4<=Gx)%N /\ read4 fuel ps Gx Z'=Some r /\ test4 P r=true /\ more r=true.
Proof.
 unfold state_test. intro H. apply when_ok in H as ([Gx Z'] & F & H). apply andb_prop in H as [G H]. apply when_ok in H as (r & R & T).
 cbn [fst snd] in G,R. apply andb_prop in T as [T M]. apply N.leb_le in G. exists Gx,Z',r. exact (conj F (conj G (conj R (conj T M)))).
Qed.
Lemma rest4_named fuel ps Gx Z' r P : read4 fuel ps Gx Z'=Some r -> test4 P r=true ->
 forall c2,atChild 1 Fb4 2 (trlG 4 Gx plan4) (rearRuns 0 222 440 86 Gx (matI Z')) c2 ->
   exists len st,rest_ok 1 Fb4 2 (trlG 4 Gx plan4) (rearRuns 0 222 440 86 Gx (matI Z')) len st /\ swept P r len st.
Proof. intros H T c2. exact (rest4_ok fuel ps Gx Z' r P c2 H T). Qed.
Lemma fold4 Gx R src c Q : (L6K 4<=Gx)%N -> src -[tm]->* c -> TrL 4 440 86 Gx [] R (restAt 4 false (cntA 1 false) 222 (Lres 1 Fb4)) c ->
 (forall c2,atChild 1 Fb4 2 (trlG 4 Gx plan4) (rearRuns 0 222 440 86 Gx R) c2 ->
   exists len st,rest_ok 1 Fb4 2 (trlG 4 Gx plan4) (rearRuns 0 222 440 86 Gx R) len st /\ Q len st) ->
 exists len st,opened 1 Fb4 (spare 1 Fb4 len st) (endTail st) src /\ Q len st.
Proof. exact (fold_named 4 442 2 88 Gx R src c Q eq_refl eq_refl seed4 eq_refl left4 fit4 exp4 price442). Qed.
Lemma swept_open P r len st : swept P r len st -> endTail st=lin3e52_even.fzV (N.to_nat P) 0inf.
Proof. intros ((rho & cc & _ & F) & _). exact (tail_open st _ rho cc F). Qed.
Theorem state_opens more e fuel ps P x src : src -[tm]->* sdenL x -> state_test more e fuel ps P x=true ->
 exists r len st,more r=true /\ opened 1 Fb4 (spare 1 Fb4 len st) (lin3e52_even.fzV (N.to_nat P) 0inf) src /\ swept P r len st.
Proof.
 intros Pre T. apply state_parts in T as (Gx & Z' & r & Fo & G & Re & T & M).
 destruct (fold4 Gx (matI Z') src (sdenL x) (swept P r) G Pre (form4_ok e x Gx Z' Fo) (rest4_named fuel ps Gx Z' r P Re T)) as (len & st & O & S).
 rewrite (swept_open _ _ _ _ S) in O. exists r,len,st. exact (conj M (conj O S)).
Qed.
