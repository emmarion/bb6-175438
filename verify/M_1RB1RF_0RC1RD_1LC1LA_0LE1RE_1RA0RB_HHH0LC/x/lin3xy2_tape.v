(* lin3xy2_tape, by hand (stage lin3xy2): THE LINE'S ROWS WITH LEANING ROWS AMONG THEM, tape side (register and word only; no level, no price, no reading).
   A leaning row is not a rowD: it goes on from date S u with a rear Z that is not a slot.  item = a ledger row with an optional rear; None = the ledger row as it is.
   endM : a row under its own deadline, any kind.  turn_end : ANY visit at the row's date that leaves a kept rear Z gives endM (lean, strip, train visits are such turns).
   visited_keepM : one visit more.  end_anyM, rows_consM, rows_consK : passing and carrying rows below any items.
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3f27_fold lin3f27_link lin3i38_root lin3xg2_row lin3yb1_crows lin3yb1_carry lin3yb1_again lin3ya3_rows lin3w09_cut lin3e766_roll lin3e570_row lin3e732_parent lin3e323_base lin3e20_zone lin3e672_lean lin3v09_root lin3i49_form lin3e729_caller lin3e729_slots lin3e570_ready lin3e570_chain lin3e666_tail lin3e674_clock.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e565_seed lin3e570_row lin3e659_bound lin3e664_solid lin3e664_prefix lin3e695_drop lin3e716_iter lin3e716_turn lin3e716_rear lin3e318_three lin3i36_visit lin3i38_kept.
From L3 Require Import lin3b2_rle lin3e34_tr lin3e551_read lin3e594_prefix lin3e570_quiet lin3e695_turn lin3e695_edge lin3e664_head.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation rowFund := lin3e570_row.rowFund.
Local Notation tapeMap := (list run -> list run).
Definition item : Type := (rowD * option tapeMap)%type.
(* the first date after the row's own turn, and what stands behind its gaps *)
Definition fromM (u:nat) (o:option tapeMap) : nat := match o with None => u | Some _ => S u end.
Definition slotM (d:ldat) (v:fields) (o:option tapeMap) : tapeMap := match o with None => slotRuns (dP d) v | Some Z => Z end.
Definition runM (d:ldat) (r:Z) (u m:nat) (v:fields) (o:option tapeMap) (T:list run) : list run := afterPasses d r (fromM u o) (u/2) m (slotM d v o T).
Definition itemRuns (w:item) : tapeMap := match w with ((d,r,u,m,v),o) => runM d r u m v o end.
Fixpoint mRuns (L:list item) (T:list run) : list run := match L with [] => T | w::L' => itemRuns w (mRuns L' T) end.
Definition mBump (L:list item) : list item := match L with [] => [] | ((d,r,u,m,v),o)::L' => ((d,r,u,S m,v),o)::L' end.
Definition plain (ws:list rowD) : list item := map (fun w=>(w,None)) ws.
Lemma runs_plain ws T : mRuns (plain ws) T=lin3f27_fold.rowsRuns ws T.
Proof. induction ws as [|[[[[d r] u] m] v] ws IH];[reflexivity|]. cbn [plain map mRuns lin3f27_fold.rowsRuns]. fold (plain ws). rewrite IH. reflexivity. Qed.
Lemma runs_app L L' T : mRuns (L++L') T=mRuns L (mRuns L' T).
Proof. induction L as [|w L IH];[reflexivity|]. cbn [app mRuns]. rewrite IH. reflexivity. Qed.
(* 1. ONE ROW *)
Definition keepM (d:ldat) (r:Z) (u m:nat) (o:option tapeMap) : Prop :=
 fromM u o<m /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (fromM u o+a) (savedCount d r (fromM u o) (u/2) a)).
Definition endM (d:ldat) (r:Z) (h1 u m:nat) (v:fields) (o:option tapeMap) : Prop := forall A R t c,
 visitsV (dP d) (rowIn d r) m A -> overV A d r R h1 t c ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post (rearAfter d r (fromM u o) (u/2) (m-fromM u o) (slotM d v o (runsZ (Pnx (dP d)) t R))) /\ keepM d r u m o.
Definition passM (d:ldat) (r:Z) (h1 u m:nat) (v:fields) (o:option tapeMap) : Prop := forall A R t c,
 visitsV (dP d) (rowIn d r) m A -> overV A d r R h1 t c ->
 exists T post dst,c -[tm]->* dst /\ A T m post dst /\ runsZ (dP d) post T=runM d r u m v o (runsZ (Pnx (dP d)) t R).
Lemma end_plain d r h1 u m v : lin3ya3_rows.rowEnd d r h1 u m v -> endM d r h1 u m v None.
Proof.
 intros E A R t c V O. destruct (E A R t c V O) as (T & post & dst & Run & End & Kp & (Hu & Vi & Ra & Li) & Next). exists T,post,dst.
 split;[exact Run|]. split;[exact End|]. split;[exact Kp|]. exact (conj Hu (conj Vi (conj Ra (conj Li Next)))).
Qed.
Lemma kept_runM d r u m v o T post X : fromM u o<m ->
 kept d r m (wideMarker d r (m-1)) T post (rearAfter d r (fromM u o) (u/2) (m-fromM u o) (slotM d v o X)) -> runsZ (dP d) post T=runM d r u m v o X.
Proof.
 intros Hu Kp. pose proof (proj2 Kp) as W. rewrite W. unfold runM,lin3e766_roll.afterPasses.
 assert (Sv:savedCount d r (fromM u o) (u/2) (m-fromM u o)=wideMarker d r (m-1)).
 { destruct (m-fromM u o) as [|j] eqn:Ej;[exfalso;clear - Ej Hu;lia|]. cbn [savedCount]. f_equal. clear - Ej Hu. lia. }
 rewrite Sv. reflexivity.
Qed.
Theorem end_passM d r h1 u m v o : endM d r h1 u m v o -> passM d r h1 u m v o.
Proof.
 intros E A R t c V O. destruct (E A R t c V O) as (T & post & dst & Run & End & Kp & (Hu & _)). exists T,post,dst.
 split;[exact (progress_evstep _ _ _ Run)|]. split;[exact End|]. exact (kept_runM d r u m v o T post _ Hu Kp).
Qed.
Lemma pass_plain d r h1 u m v : lin3xg2_row.rowPass d r h1 u m v -> passM d r h1 u m v None.
Proof. exact (fun H=>H). Qed.
(* ANY TURN AT THE DATE u = third h1 + q THAT LEAVES A KEPT REAR IS A ROW END *)
Definition turnsTo (d:ldat) (r:Z) (u:nat) (Z0:tapeMap) : Prop := forall T z j G a b,
 lin3e729_caller.returnedRow d r u z [] -> lin3e729_caller.returnFields d r u=(j,G,a,b) ->
 exists w Y,lin3e672_lean.walks (dP d) (rowIn d r u) [(passGaps d r u (u/2)++[G],a,b)] T w Y /\ kept d r (S u) (u/2) Y w (Z0 T).
Theorem turn_end d r h1 q m v Z0 : let u:=thirdDate h1+q in
 q<=3 -> (forall x,thirdDate h1<=x<u -> rowFund d r x) -> keepM d r u m (Some Z0) -> turnsTo d r u Z0 -> endM d r h1 u m v (Some Z0).
Proof.
 intros u Hq Fu Kp Turn A R t c V O. pose proof Kp as (Hm & Vi & Ra & Li & Next). cbn [fromM] in Hm,Next. pose proof V as (F & Flat & Walk).
 pose proof (flexible_over A d r F R h1 t c (runsZ (Pnx (dP d)) t R) [] O eq_refl) as (z & Ov & Start).
 set (R1:=runsZ (Pnx (dP d)) t R) in *. destruct Ov as (Pz & Ez & Et).
 destruct (risesK d r (thirdDate h1) _ z q false 0 Hq Fu Pz Ez) as (w & Act & Pw & Tw & Vw). fold u in Act,Pw.
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R1 u w c1).
 { destruct q as [|q].
   - destruct Act as (_ & _ & <-). exists c. split;[constructor|]. unfold u. rewrite Nat.add_0_r. exact Start.
   - destruct (Flat R1 (thirdDate h1) z c (S q) false 0 w ltac:(fold u;clear - Hm;lia) ltac:(clear;lia) Start Act) as (c1 & Run & Nx).
     exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Nx]. }
 destruct Mid as (c1 & Run1 & Start1).
 assert (Vis:visible w=lin3e729_caller.returnFields d r u) by (unfold u;rewrite (lin3i49_form.ret_cut d r h1 q ltac:(clear - Hq;lia));exact Vw).
 rewrite Et in Tw. pose proof (lin3e732_parent.clock_keep d r u w R1 Pw) as Old. rewrite Vis,Tw in Old. change (runsZ (Pnx (dP d)) [] R1) with R1 in Old.
 assert (Rt:lin3e729_caller.returnedRow d r u w []) by exact (conj Pw (conj Vis Tw)).
 destruct (lin3e729_caller.returnFields d r u) as [[[j G] a] b] eqn:EF.
 destruct (Turn R1 w j G a b Rt EF) as (w2 & Y & Act2 & Kp2).
 assert (Eq:runsZ (dP d) w R1=runsZ (dP d) [(passGaps d r u (u/2)++[G],a,b)] R1).
 { rewrite (proj2 Old). cbn [lin3e729_slots.slotRuns runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ (Nat.lt_le_incl _ _ Hm) (F _ _ _ _ _ _ Start1 Eq) Act2) as (c2 & Run2 & Start2).
 remember (m-S u-1) as s eqn:Es. assert (Em:m=S u+S s) by (clear - Es Hm;lia). clear Es. subst m.
 destruct (run_keptP A d r (S u) (u/2) Y w2 c2 _ (S u+S s) s F Walk Vi Ra Li Next Start2 Kp2 (le_n _)) as (T & post & dst & Run3 & End & K3).
 exists T,post,dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ Run2 Run3))|]. split;[exact End|]. split;[|exact Kp].
 cbn [fromM slotM]. replace (S u+S s-1) with (S u+s) by (clear;lia). replace (S u+S s-S u) with (S s) by (clear;lia). exact K3.
Qed.
(* 2. ONE VISIT MORE (lin3yb1_again.visited_keep for any kind) *)
Local Transparent lin3e716_iter.rearAfter lin3e716_iter.savedCount.
Theorem visited_keepM d r u M v o U : keepM d r u M o ->
 exists w T,lin3e672_lean.walks (dP d) (rowIn d r M) [] (runM d r u M v o U) w T /\ runsZ (dP d) w T=runM d r u (S M) v o U.
Proof.
 intros (J & V & A & Ln & Ready). unfold runM. set (B:=slotM d v o U). set (x:=fromM u o) in *. set (y:=u/2) in *.
 destruct (M-x) as [|a] eqn:Ea;[lia|]. assert (EM:x+a=M-1) by lia.
 destruct (Ready (S a)) as (Mle & Fits & Fc & Digit & Permit).
 replace (x+S a) with M in Mle,Fits,Fc,Digit,Permit by lia. set (h:=savedCount d r x y (S a)) in *.
 assert (Eh:h=wideMarker d r (M-1)) by (unfold h;cbn [savedCount];rewrite EM;reflexivity).
 set (Q:=rearAfter d r x y (S a) B) in *.
 assert (OutE:afterPasses d r x y M B=lin3e20_zone.trailRuns (passGaps d r M h) Q) by (unfold lin3e766_roll.afterPasses;rewrite Ea;reflexivity).
 assert (I:intact d r M h) by (rewrite Eh;pose proof (proj1 (proj2 (usable d r (M-1) V))) as Us;replace (S (M-1)) with M in Us by lia;exact Us).
 assert (Old:kept d r M h Q [(passGaps d r M h,None,None)] Q) by (split;[exact I|];cbn [runsZ runsA runsB];reflexivity).
 destruct (turn_kept _ _ _ _ _ _ _ V A Ln Permit Old Mle Fits Fc Digit) as (Y & pre & T1 & post & Eq & Act & Out).
 exists post,T1. split.
 - refine (lin3v09_root.walk_tail (dP d) _ [] _ pre Y post T1 _ Act). rewrite <-Eq,OutE. cbn [runsZ runsA runsB]. reflexivity.
 - rewrite (proj2 Out). unfold lin3e766_roll.afterPasses. replace (S M-x) with (S (S a)) by lia. cbn [savedCount rearAfter].
   replace (x+S a) with M by lia. fold h Q. reflexivity.
Qed.
(* 3. LISTS OF ROWS *)
Definition rowsPassM (P:nat) (g:nat->Z) (l:list (ldat*Z)) (h m mA:nat) (L:list item) : Prop := forall A R t c,
 visitsV P g mA A -> stackV A l R h t c -> exists T post dst,c -[tm]->* dst /\ A T m post dst /\ runsZ P post T=mRuns L (runsZ (topP P l) t R).
Theorem rows_nilM P g h mA : rowsPassM P g [] h h mA [].
Proof. intros A R t c _ S0. exists R,t,c. split;[constructor|]. split;[exact S0|reflexivity]. Qed.
Theorem rows_consM P g d r l h h1 u m mA v o L :
 P=dP d -> (forall x,x<mA -> g x=rowIn d r x) -> lin3xg2_row.rowGate d r h1 -> thirdDate h1<=m -> m<=mA ->
 passM d r h1 u m v o -> rowsPassM (Pnx (dP d)) (childClock d r) l h h1 h1 L -> rowsPassM P g ((d,r)::l) h m mA (((d,r,u,m,v),o)::L).
Proof.
 intros -> Eg [Rg Pay] Hu Hm RP Up A R t c V S0. cbn [stackV] in S0. pose proof (visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg (Nat.le_trans _ _ _ Hu Hm) Pay V1) as V2.
 destruct (Up _ _ _ _ V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (RP A T1 post1 c1 (visits_less _ _ _ _ _ Hm V1) O1) as (T & post & dst & Run2 & End & W).
 exists T,post,dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. split;[exact End|]. cbn [mRuns itemRuns topP]. rewrite <-W1. exact W.
Qed.
(* the word above a carrying row: the head visited once more *)
Definition liftM (b:bool) (L:list item) : list item := if b then mBump L else L.
Definition headKeepsM (P:nat) (x:Z) (h1:nat) (L:list item) : Prop := exists d' r' u' v' o' L0,L=((d',r',u',h1,v'),o')::L0 /\ dP d'=P /\ rowIn d' r' h1=x /\ keepM d' r' u' h1 o'.
Definition endBM (b:bool) (d:ldat) (r:Z) (h1 u m:nat) (v:fields) (o:option tapeMap) : Prop := if b then lin3yb1_carry.carryEnd d r h1 u m v /\ o=None else endM d r h1 u m v o.
Lemma end_anyM b d r h1 u m v o L : endBM b d r h1 u m v o -> (b=true -> headKeepsM (Pnx (dP d)) (childClock d r h1) h1 L) ->
 forall A R t c X,visitsV (dP d) (rowIn d r) m A -> overV A d r R h1 t c -> runsZ (Pnx (dP d)) t R=mRuns L X ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post (rearAfter d r (fromM u o) (u/2) (m-fromM u o) (slotM d v o (mRuns (liftM b L) X))) /\ keepM d r u m o.
Proof.
 intros E H A R t c X V O Ew. destruct b;cbn [endBM liftM] in *.
 - destruct E as (E & ->). destruct (H eq_refl) as (d' & r' & u' & v' & o' & L0 & -> & EP & Ex & Kp). cbn [mRuns itemRuns mBump] in Ew |- *.
   destruct (visited_keepM d' r' u' h1 v' o' (mRuns L0 X) Kp) as (w & T' & Wk & Eb). rewrite EP,Ex,<-Ew in Wk. rewrite EP in Eb.
   destruct (E A R t c w T' V O Wk) as (T & post & dst & Run & End & Kd & (Hu & Vi & Ra & Li) & Next). rewrite Eb in Kd. exists T,post,dst.
   split;[exact Run|]. split;[exact End|]. split;[exact Kd|]. exact (conj Hu (conj Vi (conj Ra (conj Li Next)))).
 - destruct (E A R t c V O) as (T & post & dst & Run & End & Kd & F). rewrite Ew in Kd. exists T,post,dst. exact (conj Run (conj End (conj Kd F))).
Qed.
Theorem rows_consK P g d r l h h1 u m mA v L :
 P=dP d -> (forall x,x<mA -> g x=rowIn d r x) -> lin3xg2_row.rowGate d r h1 -> thirdDate h1<=m -> m<=mA ->
 lin3yb1_carry.carryEnd d r h1 u m v -> headKeepsM (Pnx (dP d)) (childClock d r h1) h1 L ->
 rowsPassM (Pnx (dP d)) (childClock d r) l h h1 h1 L -> rowsPassM P g ((d,r)::l) h m mA (((d,r,u,m,v),None)::mBump L).
Proof.
 intros -> Eg [Rg Pay] Hu Hm RP Hk Up A R t c V S0. cbn [stackV] in S0. pose proof (visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg (Nat.le_trans _ _ _ Hu Hm) Pay V1) as V2.
 destruct (Up _ _ _ _ V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (end_anyM true d r h1 u m v None L (conj RP eq_refl) (fun _=>Hk) A T1 post1 c1 _ (visits_less _ _ _ _ _ Hm V1) O1 W1) as (T & post & dst & Run2 & End & Kp & (Lt & _)).
 exists T,post,dst. split;[exact (evstep_trans _ _ _ _ Run1 (progress_evstep _ _ _ Run2))|]. split;[exact End|].
 cbn [mRuns itemRuns topP]. exact (kept_runM d r u m v None T post _ Lt Kp).
Qed.
