From L3 Require lin3e103_asc lin3e318_three lin3e371_end lin3e521_scale lin3e540_visit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_ready lin3e577_tick lin3e570_row lin3e570_chain lin3e582_flow lin3e583_pass lin3e583_block lin3e583_chain lin3e636_ports lin3e664_prefix lin3e665_align lin3e666_tail lin3e672_lean lin3e674_clock lin3e674_lift lin3e675_zero.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition overV (A:visitState) d r : visitState :=
 fun R h t c => exists z, overRow d r h z t /\ A R (thirdDate h) z c.
Definition visitsV P (g:nat->Z) m (A:visitState) :=
 flexible P A /\ flatVisits P g m A /\ walkingVisits P g m A.
Lemma third_add h q : thirdDate (h+q)=thirdDate h+4*q.
Proof. unfold thirdDate. lia. Qed.
Theorem flexible_over A d r : flexible (dP d) A -> flexible (Pnx (dP d)) (overV A d r).
Proof.
 intros F R j z c T w (v & B & H) E. unfold overRow in B.
 destruct (slots_tail _ _ _ _ _ _ _ _ _ B E) as (y & L & Eq).
 exists y. exact (conj L (F _ _ _ _ _ _ H Eq)).
Qed.
Theorem flat_over A d r m M : RegA (dP d) -> thirdDate M<=m -> (forall l,l<=M -> routePaid d r l) ->
 flatVisits (dP d) (rowIn d r) m A -> flatVisits (Pnx (dP d)) (childClock d r) M (overV A d r).
Proof.
 intros Rg HM Pay Flat R j t c q a p w Hj Hq (z & O & Start) Act.
 destruct (route_chain d r j q z t a p a p w Rg (fun i H=>Pay i ltac:(lia)) O Act) as (y & Low & O').
 pose proof (third_add j q) as E1. pose proof (third_add (j+q) (M-(j+q))) as E2.
 replace (j+q+(M-(j+q))) with M in E2 by lia.
 destruct (Flat R (thirdDate j) z c (4*q) a p y ltac:(lia) ltac:(lia) Start Low) as (dst & Run & End).
 exists dst. split;[exact Run|]. exists y. split;[exact O'|]. rewrite E1. exact End.
Qed.
Theorem walking_over A d r m M : RegA (dP d) -> thirdDate M<=m -> (forall l,l<=M -> routePaid d r l) ->
 flatVisits (dP d) (rowIn d r) m A -> walkingVisits (dP d) (rowIn d r) m A ->
 walkingVisits (Pnx (dP d)) (childClock d r) M (overV A d r).
Proof.
 intros Rg HM Pay Flat Walk R j t c v Tail Hj (z & O & Start) Run.
 destruct (walking_parent d r j z R Tail t v Rg (fun l H=>Pay l ltac:(lia)) O Run) as (s & w & Path & Step & O').
 pose proof (third_add (S j) (M-S j)) as E2. replace (S j+(M-S j)) with M in E2 by lia.
 assert (E1:thirdDate (S j)=S (thirdDate j+3)) by (unfold thirdDate;lia).
 destruct (Flat R (thirdDate j) z c 3 false 0 s ltac:(lia) ltac:(lia) Start Path) as (mid & Move & Next).
 destruct (Walk R (thirdDate j+3) s mid w Tail ltac:(lia) Next Step) as (dst & Back & Done).
 exists dst. split;[exact (progress_trans _ _ _ _ Move Back)|].
 exists w. split;[exact O'|]. rewrite E1. exact Done.
Qed.
Lemma route_still P r a p z b e w : routeAt P r a p z b e w -> e=p -> goesUp P r z w /\ a=b.
Proof.
 intros H E. destruct H.
 - split;[assumption|reflexivity].
 - exfalso. pose proof (lin3e540_visit.short_grows j p). unfold e in E. lia.
 - exfalso. unfold lin3e521_scale.dbHeight,lin3e371_end.endHeight in E. lia.
Qed.
Lemma actions_order P f q : forall u a p z b e w, routeActions P f u q a p z b e w -> p<=e.
Proof.
 induction q as [|q IH];intros u a p z b e w H.
 - destruct H as (_ & -> & _). apply le_n.
 - destruct H as (h & i & v & A & Y). pose proof (route_order _ _ _ _ _ _ _ _ A). pose proof (IH _ _ _ _ _ _ _ Y). lia.
Qed.
Theorem flat_of_walking P g m A : walkingVisits P g m A -> flatVisits P g m A.
Proof.
 intros Walk R j t c q. revert R j t c.
 induction q as [|q IH];intros R j t c a p w Hj Hq Start Act;[lia|].
 destruct Act as (h & i & v & A1 & Y).
 pose proof (route_order _ _ _ _ _ _ _ _ A1) as O1. pose proof (actions_order _ _ _ _ _ _ _ _ _ _ Y) as O2.
 assert (i=p) by lia. subst i.
 destruct (route_still _ _ _ _ _ _ _ _ A1 eq_refl) as (Up & <-).
 assert (W:walks P (g j) t R v R).
 { intros X G. exact (lin3e103_asc.ascV_W _ _ _ _ _ _ (Up X) G R). }
 destruct (Walk R j t c v R ltac:(lia) Start W) as (mid & Run & Next).
 destruct q as [|q].
 - destruct Y as (_ & _ & <-). exists mid. replace (j+1) with (S j) by lia. exact (conj Run Next).
 - destruct (IH R (S j) v mid a p w ltac:(lia) ltac:(lia) Next Y) as (dst & Run2 & End).
   exists dst. replace (j+S (S q)) with (S j+S q) by lia. exact (conj (progress_trans _ _ _ _ Run Run2) End).
Qed.
Theorem walking_visits P g m A : flexible P A -> walkingVisits P g m A -> visitsV P g m A.
Proof. intros F W. exact (conj F (conj (flat_of_walking P g m A W) W)). Qed.
Lemma visits_ext P g g' m A : (forall u,u<m -> g u=g' u) -> visitsV P g m A -> visitsV P g' m A.
Proof.
 intros E (F & _ & Walk). apply walking_visits;[exact F|].
 intros R j t c v Tail Hj Start Run. rewrite <-(E j ltac:(lia)) in Run. exact (Walk R j t c v Tail Hj Start Run).
Qed.
Definition fromV (A:visitState) (u0:nat) : visitState := fun R u z c => u0<=u /\ A R u z c.
Lemma visits_from P g g' m A u0 : (forall u,u0<=u<m -> g u=g' u) -> visitsV P g m A -> visitsV P g' m (fromV A u0).
Proof.
 intros E (F & _ & Walk). apply walking_visits.
 - intros R j z c T w [L H] Eq. exact (conj L (F _ _ _ _ _ _ H Eq)).
 - intros R j t c v Tail Hj [L Start] Run. rewrite <-(E j ltac:(lia)) in Run.
   destruct (Walk R j t c v Tail Hj Start Run) as (dst & Mv & End). exists dst. split;[exact Mv|]. split;[lia|exact End].
Qed.
Lemma visits_less P g m m' A : m'<=m -> visitsV P g m A -> visitsV P g m' A.
Proof.
 intros L (F & Flat & Walk). split;[exact F|]. split.
 - intros R j t c q a p w Hj Hq. exact (Flat R j t c q a p w ltac:(lia) Hq).
 - intros R j t c v Tail Hj. exact (Walk R j t c v Tail ltac:(lia)).
Qed.
Theorem over_visits A d r m M : RegA (dP d) -> thirdDate M<=m -> (forall l,l<=M -> routePaid d r l) ->
 visitsV (dP d) (rowIn d r) m A -> visitsV (Pnx (dP d)) (childClock d r) M (overV A d r).
Proof.
 intros Rg HM Pay (F & Flat & Walk).
 split;[exact (flexible_over A d r F)|].
 split;[exact (flat_over A d r m M Rg HM Pay Flat)|exact (walking_over A d r m M Rg HM Pay Flat Walk)].
Qed.
Fixpoint stackV (A:visitState) (l:list (ldat*Z)) : visitState :=
 match l with [] => A | (d,r)::l' => stackV (overV A d r) l' end.
Inductive towerV : list (ldat*Z) -> nat -> (nat->Z) -> nat -> nat -> (nat->Z) -> nat -> Prop :=
| tv_nil P g m M : M<=m -> towerV [] P g m P g M
| tv_cons d r l P g m M1 P' g' M :
   P=dP d -> (forall u,u<m -> g u=rowIn d r u) -> RegA (dP d) -> thirdDate M1<=m ->
   (forall i,i<=M1 -> routePaid d r i) ->
   towerV l (Pnx (dP d)) (childClock d r) M1 P' g' M ->
   towerV ((d,r)::l) P g m P' g' M.
Theorem tower_visits l : forall A P g m P' g' M,
 towerV l P g m P' g' M -> visitsV P g m A -> visitsV P' g' M (stackV A l).
Proof.
 induction l as [|[d r] l IH];intros A P g m P' g' M T V.
 - inversion T as [P0 g0 m0 M0 HM|];subst. cbn [stackV]. exact (visits_less _ _ _ _ _ HM V).
 - inversion T as [|d0 r0 l0 P0 g0 m0 M1 P1 g1 M0 EP Eg Rg HM Pay T'];subst. cbn [stackV].
   apply (IH _ _ _ _ _ _ _ T').
   exact (over_visits A d r m M1 Rg HM Pay (visits_ext _ _ _ _ _ Eg V)).
Qed.
Inductive cutsV : nat -> (nat->Z) -> list (ldat*Z) -> nat -> nat -> nat -> Prop :=
| cv_nil P g h mA : h<=mA -> cutsV P g [] h h mA
| cv_cons P g d r l h h1 m mA i q :
   P=dP d -> (forall u,u<mA -> g u=rowIn d r u) -> RegA (dP d) -> (forall j,j<=h1 -> routePaid d r j) ->
   cutsV (Pnx (dP d)) (childClock d r) l h h1 h1 ->
   q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
   viable d r -> dlam d=lamT i -> lin3e318_three.rapid d -> durable d r (thirdDate h1+q) ->
   thirdDate h1+q<m -> m<=mA ->
   fitsRow d r (thirdDate h1+q) ((thirdDate h1+q)/2) -> turnWindow d r i (thirdDate h1+q) m ->
   cutsV P g ((d,r)::l) h m mA.
