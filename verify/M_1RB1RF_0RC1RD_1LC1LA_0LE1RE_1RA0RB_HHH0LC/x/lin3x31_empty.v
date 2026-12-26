From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e34_tr lin3e512_turn lin3e525_tick lin3e558_quiet lin3e594_prefix lin3e664_solid lin3e670_full lin3e672_lean lin3e675_zero lin3e695_base lin3e716_empty lin3e716_iter lin3e716_rear lin3e729_slots lin3f27_fold lin3h05_origin lin3h07_all lin3h07_young lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_plan lin3h17_e512_turn lin3h17_e546_gate lin3h68_root lin3h70_root lin3h90_root lin3h92_meter lin3h92_walk lin3h99_nine lin3r_rules lin3w09_root lin3x03_budget lin3x03_mid lin3x03_root lin3x03_site lin3x08_ready lin3x08_tick lin3x10_root.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist lin3h15_e525_plan lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation kept := lin3e716_rear.kept.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Definition emptySlot (n C:nat) (v:lin3e257_budget.fields) : lin3e257_budget.fields :=
 let '(mm,G,_,b):=v in (mm,lin3e525_tick.sixGap (upperP (level n)),Some (lin3e716_empty.extraPay (low n) (seed n) C (markerAt 2 C) G),b).
Definition emptyRow (n m t0:nat) : lin3e257_budget.fields := emptySlot n (cutDate m t0) (cutRow n m t0).
Definition emptyRootAt (n m t0:nat) : Prop :=
 (forall Q,Q<cutDate m t0 -> @lin3h17_e546_gate.rootLimit true (level n) Q) /\ ~ @lin3h17_e546_gate.rootLimit true (level n) (cutDate m t0) /\
 lin3h68_root.rootEmptyL true (level n) (cutDate m t0) /\ S (cutDate m t0)<lastTurnL (level n).
Lemma mark_next C : C mod 2=0 -> markerAt 2 (S C)=S (C/2).
Proof.
 intro E. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite E in D.
 unfold lin3e259_index.markerAt. symmetry. apply (Nat.div_unique (S C+1) 2 (S (C/2)) 0);lia.
Qed.
Local Transparent lin3e675_zero.fitsRow.
Theorem ready_empty n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C -> C mod 2=0 -> S C<lastTurnL (level n) -> lin3x08_ready.rootReady n (S C).
Proof.
 intros K F Ev Late. destruct (lin3x10_root.ready_any n C K F Late) as (FD & Keep & _).
 split;[exact FD|]. split;[|exact Late].
 rewrite (mark_next C Ev). destruct (lin3x10_root.half_even C Ev) as [_ E2].
 pose proof (Keep 0) as Kp. cbn [lin3e716_iter.savedCount] in Kp. rewrite Nat.add_0_r in Kp. destruct Kp as (_ & Fit & Force & _).
 rewrite E2 in Fit. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL true k K) as [V Rap].
 pose proof (lin3h70_root.bottom_ageL true k C K F) as Age. pose proof Age as Age0. unfold lin3h15_base.first_date in Age0. change (@lin3h15_base.irr true) with true in Age0.
 pose proof (Nat.Div0.mul_div_le C 2) as X.
 refine (lin3e716_iter.keep_later (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C) (S (C/2)) 0 V eq_refl Rap _ _ _ Force _).
 - intros v i L J B. refine (lin3x08_tick.bottom_landL true k C v i K F ltac:(clear - L;lia) _ B).
   unfold lin3e259_index.markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono (S C) (v+1) 2 ltac:(clear - L;lia))).
 - clear - X Age0. lia.
 - unfold lin3e675_zero.fitsRow in Fit |- *. cbv zeta in Fit |- *. left. destruct Fit as [Y|[Y _]];clear - Y;lia.
 - intros Q j L J. pose proof (Nat.Div0.mul_div_le (S C) 2) as X2.
   rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true k (S Q) j ltac:(clear - K;lia) ltac:(clear - X2 J L;lia)) ltac:(clear - X2 J L Age;lia)).
Qed.
Theorem empty_contact n C G b (T:list run) :
 7<=level n -> C mod 2=0 -> 0<C -> lin3h68_root.firstOverL true (level n) C -> lin3h68_root.rootEmptyL true (level n) C ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 @lin3h15_e505_step.fundsAt true (level n) C (markerAt 2 C,G,None,b) ->
 exists w,lin3e672_lean.walks (upperP (level n)) (@lin3h15_e504_hist.due true (level n) C)
   (@lin3h15_e505_step.line true (level n) C (markerAt 2 C,G,None,b) []) T w T /\
  kept (low n) (seed n) (S C) (markerAt 2 (S C)) T w (slotRuns (upperP (level n)) (emptySlot n C (markerAt 2 C,G,None,b)) T).
Proof.
 intros K Ev C0 F [_ X] Old Fu. rewrite (mark_next C Ev). destruct (lin3x10_root.half_even C Ev) as [E1 _].
 destruct (lin3h70_root.bottom_readyL true (level n) K) as [V Rap].
 assert (J:markerAt 2 C<=C) by (rewrite E1;pose proof (Nat.Div0.mul_div_le C 2) as Y;clear - Y;lia).
 destruct (lin3e670_full.full_price (low n) (seed n) C (markerAt 2 C) V J X
   (fun i L=>lin3x08_tick.bottom_landL true (level n) C C i K F (le_n _) L)) as [Pay Next].
 assert (W:lin3e594_prefix.saved (low n) (seed n) C (markerAt 2 C)=@lin3h15_e504_class.writes true (level n) C (markerAt 2 C)).
 { apply lin3h90_root.bottom_writesL;[clear - K;lia|exact C0]. }
 destruct (lin3e716_empty.extra_kept (low n) (seed n) C (markerAt 2 C) G b T (proj1 V) Old J Pay
   ltac:(apply lin3e558_quiet.give_stock;rewrite W;exact Fu) Next) as (w & Act & Kp).
 exists w. split.
 - rewrite <-(lin3h70_root.bottom_cashL true (level n) C) by (clear - K;lia).
   unfold lin3h15_e505_step.line,lin3h15_e505_step.frame. rewrite <-W.
   exact (lin3x08_tick.goes_walk _ _ _ _ _ Act).
 - rewrite E1 in Kp at 1. exact Kp.
Qed.
Theorem empty_refusal n C G b (FbN:N) ws X (T:list run) (post:list lev) (c:Q*tape) :
 7<=level n -> C mod 2=0 -> lin3h05_origin.first_dateO true (level n)<=C -> 0<C ->
 lin3h68_root.firstOverL true (level n) C -> lin3h68_root.rootEmptyL true (level n) C -> S C<lastTurnL (level n) ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 @lin3h15_e505_step.fundsAt true (level n) C (markerAt 2 C,G,None,b) ->
 freeAtT n FbN T C (@lin3h15_e505_step.line true (level n) C (markerAt 2 C,G,None,b) post) c ->
 runsZ (Pnx (upperP (level n))) post T=rowsRuns ws X ->
 exists dst,c -[tm]->+ dst /\ lin3x03_root.atRefusalV n (S C) (emptySlot n C (markerAt 2 C,G,None,b)) FbN ws X dst.
Proof.
 intros K Ev FD C0 F Em Late Old Fu Fr Eq.
 destruct (empty_contact n C G b (rowsRuns ws X) K Ev C0 F Em Old Fu) as (w & Act & Kp).
 assert (Fr1:freeAtT n FbN (rowsRuns ws X) C (@lin3h15_e505_step.line true (level n) C (markerAt 2 C,G,None,b) []) c).
 { refine (lin3x03_site.free_split n FbN T C _ c _ _ Fr _).
   unfold lin3h15_e505_step.line,lin3h15_e505_step.frame. cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. rewrite Eq. reflexivity. }
 rewrite (@lin3h15_e525_plan.amount_at true) in Act. rewrite <-lin3h07_all.free_true in Fr1.
 destruct (lin3h92_walk.walk_budgetO true n FbN _ C _ c _ w FD
   (lin3x03_budget.budget_beforeU n C K ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Fr1 Act) as (c1 & R1 & F1).
 rewrite lin3h07_all.free_true in F1.
 pose proof (ready_empty n C K F Ev Late) as (_ & Keep & _).
 pose proof (lin3x10_root.ready_any n C K F Late) as RA.
 destruct (lin3h70_root.bottom_readyL true (level n) K) as [V Rap].
 destruct (lin3e716_iter.run_kept (lin3x10_root.onDate n C FbN) (low n) (seed n) (S C) (markerAt 2 (S C)) _ w c1 _ (lastTurnL (level n)) (lastTurnL (level n)-S C)
   (lin3x10_root.date_split n C FbN) (lin3x10_root.date_walks n C K RA FbN) V Rap
   (lin3e695_base.root_lined (level n) K) Keep (conj (le_n _) F1) Kp ltac:(clear - Late;lia)) as (T' & w' & dst & Run & [_ At] & [I Wd]).
 rewrite (lin3x03_site.last_countU n (S C) Late) in I,Wd.
 replace (S C+(lastTurnL (level n)-S C)) with (lastTurnL (level n)) in At,I,Wd by (clear - Late;lia).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ R1 Run)|]. exists T',w'. exact (conj At (conj I Wd)).
Qed.
Lemma even_row n m t0 : t0=0 \/ t0=2 -> exists G b,cutRow n m t0=(markerAt 2 (cutDate m t0),G,None,b).
Proof.
 intros [->| ->].
 - replace (markerAt 2 (cutDate m 0)) with (2*m+4+2) by (unfold lin3e259_index.markerAt,lin3x03_mid.cutDate;apply (Nat.div_unique _ 2 _ 1);clear;lia).
   eexists _,_. reflexivity.
 - replace (markerAt 2 (cutDate m 2)) with (S (2*m+4+2)) by (unfold lin3e259_index.markerAt,lin3x03_mid.cutDate;apply (Nat.div_unique _ 2 _ 1);clear;lia).
   eexists _,_.
   change (cutRow n m 2) with (@lin3h15_e505_step.advance true (level n) (S (2*((2*m+4)+2))) (@lin3h15_e505_step.advance true (level n) (2*((2*m+4)+2))
     (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4))))).
   rewrite lin3h99_nine.two_adv. reflexivity.
Qed.
Lemma even_date m t0 : t0=0 \/ t0=2 -> cutDate m t0 mod 2=0.
Proof.
 intros [->| ->];unfold lin3x03_mid.cutDate.
 - replace (2*(2*m+4+2)+0) with ((2*m+6)*2) by (clear;lia). apply Nat.Div0.mod_mul.
 - replace (2*(2*m+4+2)+2) with ((2*m+7)*2) by (clear;lia). apply Nat.Div0.mod_mul.
Qed.
Theorem root_empty n m t0 : 7<=level n -> level n<=16*m+43 -> t0=0 \/ t0=2 -> emptyRootAt n m t0 ->
 (forall Q,Q<cutDate m t0 -> lin3h05_origin.roomAtO true n Q) ->
 lin3w09_root.rootPart n m (S (cutDate m t0)) (emptyRow n m t0).
Proof.
 intros K HD T0 (Lim & Over & Em & Late) Room FbN ws X c (T1 & post1 & Fr & Y & W2).
 assert (T3:t0<=3) by (clear - T0;lia).
 assert (C0:0<cutDate m t0) by (unfold lin3x03_mid.cutDate;clear;lia).
 assert (F:lin3h68_root.firstOverL true (level n) (cutDate m t0)) by (split;[exact Lim|exact Over]).
 destruct (lin3x03_root.root_quietC n m t0 T3 HD K Lim Room FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & _ & Fu & So)).
 fold (cutRow n m t0) in Far,Fu. unfold emptyRow.
 destruct (even_row n m t0 T0) as (G & b & E).
 change (freeAtT n FbN T1 (cutDate m t0) (@lin3h15_e505_step.line true (level n) (cutDate m t0) (cutRow n m t0) post1) c3) in Far.
 change (@lin3h15_e505_step.fundsAt true (level n) (cutDate m t0) (cutRow n m t0)) in Fu.
 rewrite E in Far,Fu |- *.
 assert (I0:lin3e664_solid.intact (low n) (seed n) (cutDate m t0) (markerAt 2 (cutDate m t0))).
 { unfold lin3e664_solid.intact. rewrite lin3h90_root.bottom_writesL;[exact So|clear - K;lia|exact C0]. }
 assert (FD:lin3h05_origin.first_dateO true (level n)<=cutDate m t0).
 { exact (lin3x03_site.date_early n (cutDate m t0) K Lim Over). }
 destruct (empty_refusal n (cutDate m t0) G b FbN ws X T1 post1 c3 K (even_date m t0 T0) FD C0 F Em Late I0 Fu Far W2) as (dst & Run4 & At).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (progress_evstep _ _ _ Run4))|exact At].
Qed.
Theorem empty_ready n m t0 : 7<=level n -> t0=0 \/ t0=2 -> emptyRootAt n m t0 -> lin3x08_ready.rootReady n (S (cutDate m t0)).
Proof. intros K T0 (Lim & Over & _ & Late). exact (ready_empty n _ K (conj Lim Over) (even_date m t0 T0) Late). Qed.
