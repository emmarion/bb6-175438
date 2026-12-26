(* lin3xu2_row (part law, shape B of lin3exu Q41): the ROW LIFTS of the cascade.  Any frame d, any row (rs any list, so any row index), no route, no level; the residue only through `windowed`.
   cascade_row  strip j, contact inside the slot marker (lin3xd0_row.shortScan);  high_row  strip S i, price past the slot marker (last landing at size P - 1, as in the lean law);
   lean_row     15A > 512 X: the register falls as a whole train of size q (the lean law's tape at i = 0). *)
From BusyCoq Require BB62.
From L3 Require lin3xt9_core lin3exk_contact lin3xd0_row lin3e775_law lin3e775_slot lin3e0_fastphi lin3e775_budget lin3e775_path lin3e775_seed lin3e775_walk lin3e776_enough lin3e230_enter.
From L3 Require Import lin3e15_ucls lin3e15_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e276_trail.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_train lin3d28_dd lin3s3_ret lin3e12_ret lin3m2_ahalf lin3s7_blk lin3e8_arith lin3e9_ret lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_law lin3e17_val lin3e17_ret lin3e20_asc lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e525_pass lin3e40_cross lin3e767_cross lin3e38_sz lin3e223_place lin3e280_gap lin3e672_lean lin3e774_residue lin3e38_lvl lin3e257_measured lin3e103_asc lin3e108_end.
From L3 Require Import lin3e772_index lin3e775_drop lin3e775_base lin3e775_clock lin3e775_law lin3e775_walk lin3e775_child lin3xu2_seed lin3xu2_seek lin3xu2_fall lin3xu2_core lin3xu2_enter.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope Z_scope.

(* the markers a visit leaves, first dropped first, then its token *)
Definition dropped (ms:list Z) (tok:Z) := map (fun m=>Z.to_N (m-2)) ms++[Z.to_N (tok-2)].
Definition shortTape g R q n T := sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R.
Definition cascadeBack P j x g R := let '(ws,(q,n,T,v)):=cascade P j x in trailRuns (dropped (ws++[v]) (shortToken q n T)) (shortTape g R q n T).
Definition highBack P i x g R := let '(ws,(q,n,T,v)):=cascadeH P i x in trailRuns (dropped ((sixLabel P::ws)++[v]) (shortToken q n T)) (shortTape g R q n T).
Definition leanBack P i x g R := let '(ws,(q,n,T,v)):=cascadeH P i x in trailRuns (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*Lp q+2))) (placeTape q n T g R).

Lemma gaps_many ms : forall m t,
 gapsR (rev (map Z.to_N (m::ms))) t=[S0]^^(N.to_nat (Z.to_N m-2)) *> trailR (map (fun m=>Z.to_N (m-2)) ms) ([S1]^^6 *> t).
Proof.
 intros m t. cbn [map]. rewrite gapsR_trail,map_map. do 2 f_equal. apply map_ext. intro z. lia.
Qed.
Lemma lift P r rs X Y s n g R Bs ms tok W :
 (1<=P)%nat -> X=Z.of_N (6+3*s+n) -> left_labels P rs r s n Bs -> ge2 Bs -> ms<>[] -> Forall (fun m=>6<=m) ms -> 2<=tok ->
 (forall l,lin3e230_enter.upAt P l s n Y (trailR (gapsOf P rs++[sixGap P]) (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf))) -[tm]->+
   Walk l (rev (map Z.to_N ms)++Bs) (Z.to_N tok) W) ->
 AscWR P s n Y [(gapsOf P rs++[sixGap P],Some g,None)] R (Z.to_N X) [(gapsOf P (removelast (newL P r rs)),None,None)] (trailRuns (dropped ms tok) W).
Proof.
 intros HP EX Lab HB Ne All Tok Run l F.
 exists (rev (map Z.to_N ms)++Bs),(Z.to_N tok),W. split.
 - unfold Arr. rewrite denZ_cons,denA_some by exact HP. exact (Run l).
 - split;[apply Forall_app;split;[apply Forall_rev,Forall_map;revert All;apply Forall_impl;intros z Hz;lia|exact HB]|]. split;[lia|].
   destruct ms as [|m ms];[contradiction|].
   rewrite gapsR_app,gaps_many.
   assert (EX0:Z.to_N X=bigToken s n) by (unfold bigToken;lia). rewrite EX0.
   pose proof (restore_row P r rs s n Bs (Z.to_N m) (trailRuns (map (fun m=>Z.to_N (m-2)) ms++[Z.to_N (tok-2)]) W) Lab) as RR.
   rewrite trailRuns_den,trailR_app,trailR_one in RR. replace (Z.to_N (tok-2)) with (Z.to_N tok-2)%N in RR by lia.
   refine (eq_trans RR _). unfold restored,dropped. cbn [map app].
   rewrite !denZ_cons. cbn [runsZ runsA runsB]. rewrite !trailRuns_den,!trailR_app,?trailR_one.
   replace (Z.to_N m-2)%N with (Z.to_N (m-2)) by lia.
   replace (Z.to_N tok-2)%N with (Z.to_N (tok-2)) by lia. cbn [trailR].
   rewrite ?trailR_app. cbn [trailR]. reflexivity.
Qed.
Definition labelsFit ws v := Forall (fun m=>6<=m) ws /\ 6<=v.
Lemma fit_all ws v : labelsFit ws v -> Forall (fun m=>6<=m) (ws++[v]).
Proof. intros [A B]. apply Forall_app. split;[exact A|constructor;[exact B|constructor]]. Qed.
Lemma marks_rev ws v (Bs:list N) : rev (map Z.to_N (ws++[v]))++Bs=Z.to_N v::leftOf ws++Bs.
Proof. rewrite map_app,rev_app_distr. reflexivity. Qed.
Lemma marks_side l ws v Bs t : Walk l (Z.to_N v::leftOf ws++Bs) t=Walk l (rev (map Z.to_N (ws++[v]))++Bs) t.
Proof. rewrite marks_rev. reflexivity. Qed.
(* the shorter child's end, behind any markers *)
Lemma child_walk P start ws q n T v g R Bs :
 (q+n<=2*P)%nat -> 6<=v -> lin3e776_enough.enoughSlot P g -> childOf start ws q n T v ->
 5<=shortToken q n T /\ forall l,start (ls l (btoks Bs)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf) -[tm]->+
  Walk l (rev (map Z.to_N (ws++[v]))++Bs) (Z.to_N (shortToken q n T)) (shortTape g R q n T).
Proof.
 intros J V6 Fee (i & m & Bill & Run). pose proof (short_cost P q n T i m J Bill) as Small.
 unfold lin3e776_enough.enoughSlot in Fee. pose proof (scale_pos P) as X0.
 assert (Hg:(4100<=g)%N) by (clear - Fee X0;nia).
 assert (Room:shortCost q n T<=Z.of_N g-4) by (clear - Small Fee;lia).
 split;[exact (proj1 (short_walk q n T v i m g Bs 0inf R Bill Hg V6 Room))|]. intro l.
 rewrite marks_rev. pose proof (Run g (ls l (btoks Bs)) (den R 0inf) Hg) as Go.
 rewrite <-ls_app3,<-btoks_app in Go.
 exact (progress_trans _ _ _ _ Go (proj2 (short_walk q n T v i m g (leftOf ws++Bs) l R Bill Hg V6 Room))).
Qed.

Theorem cascade_row d r rs g R j :
 let P:=dP d in let x:=lastPaid P r rs in
 lin3xd0_row.shortScan d r rs -> (2<=dh d)%nat -> (dh d+j<P)%nat -> windowed P (dh d) x -> onStrip P j x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (cascadeBack P j x g R).
Proof.
 intros P x Scan H2 Lg W On Fee X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (lin3xd0_row.cross_short d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & Cr & E0 & CD & Labels).
 fold P in Cr,CD,Labels. fold x in CD. destruct Cr as (Ge & _ & Cross).
 pose proof (visitB P (dh d) x a b (ue (dcl d)) j Reg H2 Lg W (conj E0 CD) On) as V. unfold cascadeBack.
 destruct (cascade P j x) as [ws [[[q u] T] v]]. destruct V as [(Len & All & V6 & Hn & Sum & _) Kid].
 destruct (child_walk P _ ws q u T v g R Bs ltac:(lia) V6 Fee Kid) as [Tok Run].
 apply (lift P r rs X Y s n g R Bs (ws++[v]) (shortToken q u T) _ ltac:(pose proof (proj1 Reg);lia) ltac:(symmetry;exact E) Labels Ge).
 - destruct ws;discriminate.
 - exact (fit_all _ _ (conj All V6)).
 - lia.
 - intro l. unfold lin3e230_enter.upAt. exact (evstep_progress_trans _ _ _ _ (Cross l _) (Run l)).
Qed.

(* ---- the high entry ---- *)
(* a paid contact v at size P: it lands and the marker behind it is long.  Asked of every contact BUT the last: the last, x, is past the last landing of size P
   (x > AP P), so asking it there would make the premise empty; it lands at size P - 1 instead. *)
Definition paidAt d v := let P:=dP d in dlo d<=v<=AP P /\ LandG (dcl d) P (Z.to_N v).
Definition highScan d r rs := let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 Forall (fun v=>dlo d<=v<=AP P) rs /\ Forall (paidAt d) (removelast (newL P r rs)) /\
 0<=x /\ 0<=UKg (P-1)-UKg P+x /\ LandG (dcl d) (P-1) (Z.to_N (UKg (P-1)-UKg P+x)).
Lemma cross_front d r rs : let P:=dP d in
 LvD d -> (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) -> Forall (fun v=>dlo d<=v<=AP P) rs -> Forall (paidAt d) (removelast (newL P r rs)) ->
 CrossG [dcl d] P r (gapsOf P rs) /\ trR (KR P) r (map gz (gapsOf P rs))=newL P r rs.
Proof.
 intros P D Gap. pose proof D as (_ & _ & _ & LO & _). revert r. induction rs as [|v rs IH];intros r Rs Paid.
 - split;[exact I|reflexivity].
 - pose proof (Forall_inv Rs) as V. pose proof (Gap v V) as Big. apply Forall_inv_tail in Rs.
   assert (Gv:gz (Z.to_N (KR P+4-3*v))=gOut (KR P) v) by (unfold gz,gOut;rewrite Z2N.id by lia;lia).
   change (newL P r (v::rs)) with (r::newL P (gOut (KR P) v+4*r-KR P) rs) in Paid |- *.
   assert (Ne:newL P (gOut (KR P) v+4*r-KR P) rs<>[]) by (unfold newL;destruct rs;discriminate).
   change (r::newL P (gOut (KR P) v+4*r-KR P) rs) with ([r]++newL P (gOut (KR P) v+4*r-KR P) rs) in Paid.
   rewrite removelast_app in Paid by exact Ne. cbn [app] in Paid.
   destruct (Forall_inv Paid) as [Bd Ld]. apply Forall_inv_tail in Paid. fold P in Bd,Ld.
   destruct (IH _ Rs Paid) as [Cr Tr]. unfold gapsOf in *. cbn [map CrossG trR]. rewrite Gv,Tr.
   split;[|reflexivity]. split;[lia|]. split;[exists (dcl d);split;[left;reflexivity|exact Ld]|]. split;[lia|exact Cr].
Qed.
Lemma enter_row d r rs s n Y :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b G,ge2 Bs /\ left_labels P rs r s n Bs /\ highSlot P x a b G /\
 forall l t,lin3e230_enter.upAt P l s n Y (trailR (gapsOf P rs++[sixGap P]) (trainR (map N.to_nat (dtsN P)) t)) -[tm]->*
  pos (P-1) a b G P (ls l (btoks (N.of_nat (6*Lp P+2)::Bs))) t.
Proof.
 intros P x (D & Reg & Gap & Rs & Paid & X0 & R0 & Land) S0 Er. fold P in Reg,Gap,Rs,Paid. fold P in X0,R0,Land. fold x in X0,R0,Land.
 pose proof D as (HP & _ & (Ok & Run & Bound) & LO & _).
 fold P in HP. assert (K4:(4<=P)%nat) by (destruct Reg as [T _];lia).
 destruct (cross_front d r rs D Gap Rs Paid) as [V Q]. fold P in V,Q.
 assert (Xl:rAt (KR P) r (map gz (gapsOf P rs))=x) by (rewrite <-trR_last,Q;reflexivity).
 rewrite <-Er in V.
 destruct (crossU_run (dcl d) P Ok Run ltac:(lia) ltac:(lia) (gapsOf P rs) s n Y S0 V) as (Bs & s1 & n1 & (Ge & Hs1 & Cross) & Last & Lab).
 rewrite Er in Last,Lab. rewrite Xl in Last. rewrite Q in Lab.
 destruct (enter_high (dcl d) P s1 n1 (geOf (dcl d) Y (gapsOf P rs)) x Reg Ok Run ltac:(lia) Hs1 Last X0 R0 Land) as (a & b & Slot & Go).
 exists ((6+3*s1+n1)%N::Bs),a,b,(sixGap P-ue (dcl d))%N. split;[constructor;[lia|exact Ge]|]. split.
 - unfold left_labels. cbn [rev]. rewrite map_app. cbn [map]. rewrite Lab. f_equal. rewrite (KR_KU P ltac:(lia)). reflexivity.
 - split;[exact Slot|]. intros l t. rewrite trailR_app,trailR_one. unfold lin3e230_enter.upAt.
   eapply evstep_trans;[apply Cross|].
   change (N.of_nat (6*Lp P+2)::(6+3*s1+n1)%N::Bs) with ([N.of_nat (6*Lp P+2);(6+3*s1+n1)%N]++Bs). rewrite btoks_app,ls_app3. apply Go.
Qed.
Lemma six_label P : N.of_nat (6*Lp P+2)=Z.to_N (sixLabel P).
Proof. unfold sixLabel. rewrite LpN_eq. lia. Qed.
Lemma high_side P ws v (Bs:list N) : rev (map Z.to_N ((sixLabel P::ws)++[v]))++Bs=rev (map Z.to_N (ws++[v]))++N.of_nat (6*Lp P+2)::Bs.
Proof. rewrite six_label. cbn [app map rev]. rewrite <-app_assoc. reflexivity. Qed.
Theorem high_row d r rs g R i :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (2<=dh d)%nat -> (dh d+S i<P)%nat -> windowed P (dh d) x -> onStrip P (S i) x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (highBack P i x g R).
Proof.
 intros P x Scan H2 Lg W On Fee X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (enter_row d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & G & Ge & Labels & Slot & Cross).
 fold P in Labels,Slot,Cross. fold x in Slot.
 pose proof (visitH P (dh d) x a b G i H2 Lg W Slot On) as V. unfold highBack.
 destruct (cascadeH P i x) as [ws [[[q u] T] v]]. destruct V as [(Len & All & V6 & Hn & Sum & _) Kid].
 destruct (child_walk P _ ws q u T v g R (N.of_nat (6*Lp P+2)::Bs) ltac:(lia) V6 Fee Kid) as [Tok Run].
 apply (lift P r rs X Y s n g R Bs ((sixLabel P::ws)++[v]) (shortToken q u T) _ ltac:(pose proof (proj1 Reg);lia) ltac:(symmetry;exact E) Labels Ge).
 - discriminate.
 - exact (fit_all _ _ (conj All V6)).
 - lia.
 - intro l. rewrite high_side. exact (evstep_progress_trans _ _ _ _ (Cross l _) (Run l)).
Qed.
Theorem lean_row d r rs g R i :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (2<=dh d)%nat -> (dh d+S i<P)%nat -> windowed P (dh d) x -> 512*scale P<15*chargeAt P x ->
 (let '(_,(q,_,T,_)):=cascadeH P i x in fellAll q T) ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (leanBack P i x g R).
Proof.
 intros P x Scan H2 Lg W Hi Fell X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (enter_row d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & G & Ge & Labels & Slot & Cross).
 fold P in Labels,Slot,Cross. fold x in Slot.
 pose proof (placeH P (dh d) x a b G i H2 Lg W Slot Hi) as V. unfold leanBack.
 destruct (cascadeH P i x) as [ws [[[q u] T] v]]. destruct V as [(Len & All & V6 & Hn & Sum & _) Go].
 apply (lift P r rs X Y s n g R Bs ((sixLabel P::ws)++[v]) (Z.of_nat (6*Lp q+2)) _ ltac:(pose proof (proj1 Reg);lia) ltac:(symmetry;exact E) Labels Ge).
 - discriminate.
 - exact (fit_all _ _ (conj All V6)).
 - lia.
 - intro l. rewrite high_side,marks_rev. replace (Z.to_N (Z.of_nat (6*Lp q+2))) with (N.of_nat (6*Lp q+2)) by lia.
   refine (evstep_progress_trans _ _ _ _ (Cross l _) (Go Fell l _ g R _)). constructor;[lia|exact Ge].
Qed.
