From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e671_law lin3e696_law lin3e729_inner lin3e756_step lin3e756_wide lin3e767_rows lin3e768_choose lin3e776_step lin3e784_law lin3e786_fields lin3e786_test lin3e787_site lin3f49_tail lin3i14_e655_edge lin3i14_e682_law lin3i14_e756_wide lin3i14_e765_rows lin3i14_e768_step lin3i14_e769_entry lin3i14_e785_join lin3i14_f29_tail lin3i14_f47_edge.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e756_wide lin3i14_e756_wide lin3i14_e682_law lin3i14_e655_edge.
Import ListNotations.
From L3 Require Import lin3e767_rows.
From Coq Require Import String.
From L3 Require Import lin3e729_inner lin3e756_step lin3e776_step lin3e784_law.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3i14_e768_step lin3i14_e769_entry lin3i14_e785_join lin3e786_fields lin3e786_test lin3e671_law lin3e696_law lin3e787_site.
Local Open Scope nat_scope.
Local Transparent siteAt.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e787_stop.chooseStop lin3e786_switch.secondToll lin3e699_pin.measured.
From L3 Require Import lin3i14_e769_entry lin3i14_e785_join lin3i14_f29_tail lin3i14_f47_edge lin3i14_e765_rows lin3e776_step lin3i14_e768_step lin3e768_choose lin3e767_rows lin3f49_tail.
Local Open Scope nat_scope.
Definition savedV t u r k z : lin3e756_step.saved := fun R U =>
 (exists w,U=rear k (aboveSaved k z (k-7-z) w R) /\ preservedZ k z (k-7-z) w R /\
   tenFull k z (k-7-z) w) /\ stableTail t u r k z R.
Theorem history_v n t u g r z h src :
 Wide n t u g r z h src -> h<>Early -> history n z src (savedV t u r (level n) z).
Proof.
 intros W H.
 destruct (wide_age_ten_v _ _ _ _ _ _ _ _ W H)
   as (c & P & s & p & rho & v & R & w & L & Pay & Tail & C & Ten & (St & Dv) & Ex).
 split.
 { destruct W as [_ G]. destruct h;[exact (proj1 (proj2 G))|exact (proj1 (proj2 G))|contradiction]. }
 exists c. split;[exact P|]. exists s,p,rho,v,R,w.
 split;[exact L|]. split;[exact Pay|]. split;[exact Tail|]. split;[exact C|]. split;[exact Ten|].
 split.
 - exists w. split;[reflexivity|]. split;[|exists s,p,v;exact (conj St (conj Pay (conj Ten Ex)))]. exists s,p,rho,v. exact (conj L (conj Pay (conj Tail Ten))).
 - exists s,p,rho. exact (conj L (conj (conj St Dv) Tail)).
Qed.
Theorem entry_return_v n t u g r z h src :
 let k:=level n in Wide n t u g r z h src -> entryPrices k z h ->
 entryReturn n t u z h src (savedV t u r k z).
Proof.
 intros k W Tests. refine (join_return _ _ _ _ _ _ _ _ _ W _ Tests).
 intro N. exact (history_v _ _ _ _ _ _ _ _ W N).
Qed.
Theorem entry_to_site_v n t u g r z h src :
 let k:=level n in let D:=savedV t u r k z in
 Wide n t u g r z h src -> entryPrices k z h -> secondOK k=true -> rootCase k (rootDate k) ->
 exists c R U site mid root edge,
 src -[L3]->+ c /\ entryTen n t u z h D c /\
 c -[L3]->+ site /\ atCutoff n (entryCutoff k t u) site /\ lastTail k (k-7) R /\
 entryInfo k t u z h D R U /\ c -[L3]->* mid /\ beforeTwo n U mid /\
 mid -[L3]->+ root /\ atRoot n U root /\ root -[L3]->+ edge /\ siteAt n U edge /\ src -[L3]->+ edge.
Proof.
 intros k D W Prices OK Choice.
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 (proj1 W));lia).
 destruct (entry_return_v _ _ _ _ _ _ _ _ W Prices) as
    (c & R & U & site & mid & P & Ten & Visit & Pin & Tail & Data & Move & Start).
 destruct (to_root n U mid K (proj1 (second_decides k K) OK) Start) as (root & Path & At).
 destruct (root_site n U root K Choice At) as (edge & Go & Site).
 exists c,R,U,site,mid. exists root,edge.
 split;[exact P|]. split;[exact Ten|]. split;[exact Visit|]. split;[exact Pin|].
 split;[exact Tail|]. split;[exact Data|]. split;[exact Move|]. split;[exact Start|].
 split;[exact Path|]. split;[exact At|].
 split;[exact Go|]. split;[exact Site|].
 exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Move) Path) Go).
Qed.
Definition tenSeen k z R U :=
 let a:=k-7-z in
 exists w w',U=shortRows k z w R /\
  rear k (aboveSaved k z a w R)=rear k (aboveSaved k z a w' R) /\
  preservedZ k z a w' R /\ tenFull k z a w'.
Lemma short_v k t u r z h R U :
 h<>Early -> entryInfo k t u z h (savedV t u r k z) R U ->
 entryInfo k t u z h (savedAfter k z) R U /\ stableTail t u r k z R /\ tenSeen k z R U.
Proof.
 intros H E. destruct h;[| |contradiction];cbn [entryInfo] in *;
 destruct E as (w & A & B & (w' & C & Pz & Ex) & S0);
 (split;[exists w;exact (conj A (conj B (ex_intro _ w (conj eq_refl B))))|]);
 (split;[exact S0|]);exists w,w';exact (conj A (conj C (conj Pz Ex))).
Qed.
