From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e257_forget lin3e38_lvl lin3e38_sz lin3e39_inst lin3e41_tow lin3e42_fast lin3e551_read lin3e565_seed lin3e565_tail lin3e569_track lin3e570_row lin3e627_cost lin3e632_row lin3e636_ports lin3e640_quiet lin3e647_price lin3e650_last lin3e650_root lin3e653_find lin3e653_site lin3e764_clock lin3e91_chain lin3i14_e636_cut lin3i14_e647_cut lin3i14_e650_root lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e570_row lin3e636_ports lin3e551_read lin3e569_track lin3e257_forget lin3e38_lvl lin3e565_seed lin3i14_e647_cut lin3e647_price lin3e627_cost lin3e565_tail lin3e39_inst lin3e650_root lin3i14_e650_root lin3e650_last lin3e632_row lin3e38_sz lin3e653_find lin3e640_quiet lin3i14_e636_cut.
Import ListNotations.
From L3 Require Import lin3e764_clock lin3e653_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowFund lin3e636_base.clockState firstLoss exactRow present.
Section Start.
Variable start:nat.
Definition pinnedZ n (s:site) R dst :=
 let d:=row s in let r:=initial s in let u:=age s in let j:=marker s in
 dP d=PL (level n) (S (tier s)) /\ dlam d=lamT (tier s) /\ RegSz (dP d) /\
 failsPrice d r u /\ landsUntil d r u /\ firstLoss d r u j /\
 exists G a b t,exactRow n (Fb1R (S n)) (dateZ start s) (tier s) d r u j G a b t R dst.
Definition returnsZ n s d r m (A:visitState) :=
 forall R w c,A R m w c -> present d r m w ->
 exists dst,c -[tm]->+ dst /\ pinnedZ n s R dst.
Lemma pin_exactZ n d r i Q u j G a b t R dst :
 7<=level n -> dP d=PL (level n) (S i) -> dlam d=lamT i -> Q=stampZ start i u ->
 failsPrice d r u -> landsUntil d r u -> firstLoss d r u j ->
 exactRow n (Fb1R (S n)) Q i d r u j G a b t R dst ->
 pinnedZ n (Site i d r u) R dst.
Proof.
 intros K P L E F B J T. unfold pinnedZ,marker,dateZ. cbn [row tier initial age].
 rewrite (lost_eq _ _ _ _ J),<-E. split;[exact P|]. split;[exact L|].
 split;[rewrite P;exact (proj1 (regA_PL (level n) (S i) ltac:(lia)))|].
 split;[exact F|]. split;[exact B|]. split;[exact J|]. exists G,a,b,t. exact T.
Qed.
Lemma pin_changeZ n d r i Q m u s A :
 7<=level n -> dP d=PL (level n) (S (S i)) -> dlam d=lamT (S i) -> timedZ start (S i) Q ->
 capped n i Q d r m A -> returnsZ n s d r m A ->
 u<=m -> (u<m -> failsPrice d r u /\ landsUntil d r u) ->
 returnsZ n (update s (S i) d r m u) d r u A.
Proof.
 intros K P L T V O U H. unfold update.
 destruct (Nat.ltb_spec u m) as [B|B].
 - destruct (H B) as [F Y]. intros R w c S0 [Z0 _].
   destruct (ledger_shape _ _ _ _ _ _ Z0) as (G & a & b & t & W & _). subst w.
   destruct (visit_cutoff n i Q A m d r u G a b t R c (proj1 V) B S0 F Y)
     as (j & (J & dst & Run & End) & _).
   exists dst. split;[exact Run|]. exact (pin_exactZ _ _ _ _ _ _ _ _ _ _ _ _ _ K P L (time_eq start _ _ u T) F Y J End).
 - assert (u=m) by lia. subst u. exact O.
Qed.
Definition trackedZ n s i Q d r m A :=
 capped n i Q d r m A /\ returnsZ n s d r m A.
Theorem narrowZ n s i Q d r m A h u :
 7<=level n -> dP d=PL (level n) (S (S i)) -> dlam d=lamT (S i) -> timedZ start (S i) Q ->
 trackedZ n s i Q d r m A -> rowRules d r h -> priceStop d r m u ->
 0<u -> (dlo d<=r)%Z ->
 trackedZ n (update s (S i) d r m u) i Q d r u A.
Proof.
 intros K P L T [V O] (D & Pos & _ & _ & Land) (U & E & B) N Low.
 assert (J:u<m -> failsPrice d r u /\ landsUntil d r u).
 { intro I. assert (F:failsPrice d r u).
   { split;[exact D|]. split;[exact Pos|]. split;[exact N|].
     split;[exact (conj Low (B (u-1) ltac:(lia)))|lia]. }
   exact (conj F (Land _ F)). }
 split;[|exact (pin_changeZ n d r i Q m u s A K P L T V O U J)].
 destruct (Nat.eq_dec u m) as [->|Y];[exact V|].
 destruct (J ltac:(lia)) as [F W]. exact (first_cut _ _ _ _ _ _ _ u (proj1 V) ltac:(lia) F W).
Qed.
Lemma pin_residualZ n s d r A m j R z c :
 flatVisits (dP d) (rowIn d r) m A -> returnsZ n s d r m A ->
 j<=m<=j+3 -> (forall i,j<=i<m -> rowFund d r i) ->
 present d r j z -> phaseR (visible z)=0 -> A R j z c ->
 exists dst,c -[tm]->+ dst /\ pinnedZ n s R dst.
Proof.
 intros Flat Stop J F P V H. destruct (Nat.eq_dec j m) as [->|N].
 - exact (Stop _ _ _ H P).
 - destruct (quiet_steps d r j (m-j) z (fun i W=>F i ltac:(lia)) P ltac:(lia))
     as (w & Run & End & _).
   destruct (Flat R j z c (m-j) false 0 w ltac:(lia) ltac:(lia) H Run)
     as (mid & Move & Next).
   replace (j+(m-j)) with m in End,Next by lia.
   destruct (Stop _ _ _ Next End) as (dst & Path & Out).
   exists dst. exact (conj (progress_trans _ _ _ _ Move Path) Out).
Qed.
Lemma pin_callerZ n s ds d r m f y :
 let j:=thirdLength m in
 9<=m -> hasLimit n ds d r m ->
 returnsZ n s d r m (callerState n ds d r) ->
 (forall i,thirdDate j<=i<m -> rowFund d r i) ->
 returnsZ n s f y j (callerState n (ds++[(d,r)]) f y).
Proof.
 intros j M [V _] Stop F R w c (v & B & C & Y) _.
 destruct (last_caller _ _ _ _ _ _ _ _ _ _ C) as (z & H & P & E & _).
 rewrite clock_snoc in B,Y.
 apply (pin_residualZ n s d r _ m (thirdDate j) R z c (proj1 V) Stop (third_tail m M) F P ltac:(rewrite E;reflexivity)).
 exists v. exact (conj B (conj H Y)).
Qed.
End Start.
