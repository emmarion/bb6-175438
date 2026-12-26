(* lin3xt0_tall (stage lin3xt0): A CUT ROW WHOSE TOLL IS PAID AT THE HALF MARKER, NO FURTHER CONDITION ON THE MARKER (row index i and level k variables).
   The old laws asked the toll again two markers below (lin3w12_rowg: wideMarker+2<=u/2), or one below (lin3xe5_cut: jT+1<=u/2).  Here only tollL <= rowPrice d r u is asked.
   tall_layers: guardsV (lin3v13_scan) of the row; tall_guard: rowGuardV (lin3v13_link), entry front any of the three; linkAt: a row as one link in front of any later rows;
   links_ok: a list of such rows is a link.  freeAt (paid / unpaid / tied rows of the older laws) and the tall row are both linkAt, so they mix freely. *)
From L3 Require lin3e20_zone lin3e223_place lin3e227_upper lin3e257_budget lin3e318_three lin3e38_lvl lin3e39_inst lin3e42_fast lin3e570_row lin3e573_order lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_prefix lin3e695_drop lin3e695_turn lin3e714_train lin3e716_iter lin3e725_tag lin3e735_plain lin3e735_train lin3e729_caller lin3e9_unit lin3f10_guard lin3f27_fold lin3f27_link lin3f56_lean lin3f59_rows lin3h97_row lin3h97_scan lin3i03_meter lin3i12_fee lin3i17_zone lin3i37_row lin3i42_link lin3i42_low lin3i43_cut lin3i43_lean lin3i43_root lin3v11_tierows lin3v13_link lin3v13_scan lin3w03_size lin3w12_guards lin3w12_rowg lin3w35_link lin3xb7_link lin3xe5_cut lin3e40_w4 lin3i48_level lin3i49_form lin3e565_seed.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e41_tow lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation gfront := lin3i42_link.gfront.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation botG := lin3i42_link.botG.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation linkOK := lin3xb7_link.linkOK.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Opaque tollL wideMarker valueAt.
Section Tall.
Variables (d:ldat) (r:Z) (i u m:nat).
Hypothesis Pl : lin3e725_tag.plainRow d r.
Hypothesis Li : dlam d=lamT i.
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Mk : lin3e695_turn.markedFrom d r u.
Hypothesis Tl : (tollL (dP d)<=rowPrice d r u)%Z.
Hypothesis Pf : pricesFit d r u (u/2).
Hypothesis U2 : 2<=u.
Hypothesis UM : u<m.
Hypothesis Pos : (valueAt d r (m-1) 0<=APz (dP d))%Z.
Let V : lin3e664_prefix.viable d r := proj1 Pl.
(* pos_cut .. cut_last: the proofs of lin3xe5_cut (lin3i43_cut), which never use its hypothesis on a second marker *)
Lemma Pk v : u<=v -> v<m -> 0<wideMarker d r v.
Proof.
 intros A B. apply lin3i43_root.pos_wide;[lia|]. destruct Ra as (L & _).
 exact (Z.le_trans _ _ _ (lin3i43_cut.under_mono d r v (m-1) V ltac:(lia) ltac:(lia)) Pos).
Qed.
Lemma Kc t : lin3e716_iter.canKeep d r (u+t) (savedCount d r u (u/2) t).
Proof.
 destruct (lin3i37_row.turn_atoms d r u i V Ra Li Lu Mk Tl) as (F & Fo & Du & _).
 exact (lin3e716_iter.keep_later d r u (u/2) i V Li Ra Du ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia) F Fo Mk t).
Qed.
Lemma saved_tall : savedCount d r u (u/2) (m-u)=wideMarker d r (m-1).
Proof. replace (m-u) with (S (m-1-u)) by lia. rewrite lin3i43_root.saved_last. f_equal. lia. Qed.
Lemma positive_tall : 0<savedCount d r u (u/2) (m-u).
Proof. rewrite saved_tall. apply Pk;lia. Qed.
Lemma last_tall : pricesFit d r m (savedCount d r u (u/2) (m-u)).
Proof. rewrite saved_tall. pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as H. replace (S (m-1)) with m in H by lia. exact H. Qed.
(* first date: the marker is at most u/2, and if it is u/2 the toll is paid there *)
Lemma first_any : wideMarker d r u<u/2 \/ (wideMarker d r u=u/2 /\ (tollL (dP d)<=valueAt d r u (wideMarker d r u))%Z).
Proof.
 pose proof (proj1 (lin3e664_prefix.usable d r u V)) as Le. cbv zeta in Le.
 destruct (Nat.eq_dec (wideMarker d r u) (u/2)) as [E|N];[right|left;lia].
 split;[exact E|]. rewrite E. exact Tl.
Qed.
Theorem tall_layers : lin3v13_scan.guardsV d r u (u/2) (m-u).
Proof.
 intros a A. cbv zeta. split;[apply Pk;lia|]. split;[exact (Kc a)|]. destruct a as [|a].
 - cbn [lin3e716_iter.savedCount]. rewrite Nat.add_0_r. split;[exact Pf|]. right. split;[reflexivity|exact first_any].
 - pose proof V as (D & _ & C & _). pose proof (Kc a) as (_ & _ & Fa & _).
   destruct (lin3e663_drift.next_bar d r (u+a) i D C Li Fa) as [_ B].
   pose proof (lin3xe5_cut.retreat_two i) as R2. pose proof (Pk (u+S a) ltac:(lia) ltac:(lia)) as P. cbn [lin3e716_iter.savedCount].
   replace (u+S a) with (S (u+a)) in * by lia. split;[exact (lin3e725_tag.emitted_tags d r (u+a) Pl)|]. left. left. lia.
Qed.
(* the same with the four lean facts at the date as premise (lin3ya2_lean.row_lean gives them for every row) *)
Theorem tall_guard_lean (k:nat) mg (v:lin3e257_budget.fields) (fr:lin3f27_link.front) lo hi :
 7<=k -> i<=k -> dP d=PL k (S i) -> (lin3f56_lean.clearOK d r u /\ lin3f27_link.paidOK d r u /\ lin3f27_link.midOK d r u /\ lin3f27_link.leanOK d r u) -> rOK mg -> rOK (mg+1) -> botOKG (dP d) (FE,3) v ->
 lin3e20_zone.Pnx (dP d)+39<=lo -> hi+rowGrow d r u m+3<=limit (dP d) -> lin3v13_link.rowGuardV mg d r u (u/2) m v (fr,3) lo hi.
Proof.
 intros K I EP Lean R0 R1 Bg Lo Hi.
 destruct Lean as (_ & HA & HB & HC).
 assert (P128:128<=dP d) by (rewrite EP;pose proof (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia))) as F;lia).
 pose proof positive_tall as CP. pose proof last_tall as La.
 unfold lin3v13_link.rowGuardV. cbv zeta.
 split;[exact R0|]. split;[exact R1|]. split;[exact P128|].
 split;[intros _;exact (conj P128 (conj Lu (conj HA (conj HB HC))))|]. split;[exact tall_layers|]. split;[exact La|].
 destruct (savedCount d r u (u/2) (m-u)) as [|c] eqn:Ec;[exfalso;lia|].
 split;[unfold lin3i42_link.gapsOKG;cbn [fst snd];destruct fr;auto|].
 split;[intros _;destruct fr;cbn;split;try reflexivity;discriminate|].
 split;[|exact (conj Lo Hi)]. replace (m-u) with (S (m-1-u)) by lia. exact Bg.
Qed.
Theorem tall_guard (k:nat) mg (v:lin3e257_budget.fields) (fr:lin3f27_link.front) lo hi :
 7<=k -> i<=k -> dP d=PL k (S i) -> dkap d=kapT k i -> 2*(8*k+64+8*i)<=u -> rOK mg -> rOK (mg+1) -> botOKG (dP d) (FE,3) v ->
 lin3e20_zone.Pnx (dP d)+39<=lo -> hi+rowGrow d r u m+3<=limit (dP d) -> lin3v13_link.rowGuardV mg d r u (u/2) m v (fr,3) lo hi.
Proof.
 intros K I EP EK Ub R0 R1 Bg Lo Hi.
 exact (tall_guard_lean k mg v fr lo hi K I EP (lin3i43_lean.lean_any d r k i u K I EP Li EK Pl Ra Ub) R0 R1 Bg Lo Hi).
Qed.
End Tall.
(* ONE ROW IN FRONT OF ANY LATER ROWS: from front f to front f' *)
Definition linkAt mg (w:rowD) (f f':gfront) : Prop := let '(d,r,u,m,v):=w in forall fl lo hi ws,
 Pnx (dP d)+39<=lo+2*length ws -> hi+rowGrow d r u m+4<=limit (dP d) ->
 linkOK (mg+1)%Z (Pnx (dP d)) f' fl lo (hi+rowGrow d r u m) ws -> linkOK mg (dP d) f fl lo hi (w::ws).
Theorem link_cons mg d r u m v (f f' fl:gfront) lo hi ws :
 (forall q s,lo+2*length ws<=q<=hi -> lin3i42_link.stateG mg (dP d) f q s -> exists obj len e q',lin3i03_meter.StepM s obj len e /\
   lin3i42_link.stateG (mg+1) (Pnx (dP d)) f' q' e /\ q<=q'+2 /\ q'<=q+rowGrow d r u m /\ q+(m-u)*(dP d+3)<=q'+2 /\
   forall T,den (lin3f27_link.rowRuns d r u m v T) 0inf=obj (den T 0inf)) ->
 linkOK (mg+1)%Z (Pnx (dP d)) f' fl lo (hi+rowGrow d r u m) ws -> linkOK mg (dP d) f fl lo hi ((d,r,u,m,v)::ws).
Proof.
 intros One Rest q s Q H. cbn [length] in Q.
 destruct (One q s ltac:(lia) H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
 destruct (Rest q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
 exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [length lin3f27_fold.liftP lin3f27_fold.rowsGrow lin3f27_fold.rowsRuns lin3i42_low.rowsLowG].
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (mg+Z.of_nat (S (length ws)))%Z with (mg+1+Z.of_nat (length ws))%Z by lia;exact M2|].
 split;[lia|]. split;[lia|]. split;[lia|]. intro T. rewrite D1,D2. reflexivity.
Qed.
Theorem free_link mg w f f' : freeAt mg w f f' -> linkAt mg w f f'.
Proof.
 destruct w as [[[[d r] u] m] v]. intros (G & Fr) fl lo hi ws Lo Hi Rest. refine (link_cons mg d r u m v f f' fl lo hi ws _ Rest).
 intros q s Q H. rewrite <-Fr. exact (lin3v11_tierows.row_linkG2_lo mg d r u m v f _ hi q s (G _ hi Lo Hi) Q H).
Qed.
Theorem guard_link mg d r u m v f f' : u<m -> botG (FE,3) v=f' ->
 (forall lo hi,Pnx (dP d)+39<=lo -> hi+rowGrow d r u m+4<=limit (dP d) -> lin3v13_link.rowGuardV mg d r u (u/2) m v f lo hi) -> linkAt mg (d,r,u,m,v) f f'.
Proof.
 intros Um Fr G fl lo hi ws Lo Hi Rest. refine (link_cons mg d r u m v f f' fl lo hi ws _ Rest).
 intros q s Q H. rewrite <-Fr. exact (lin3w35_link.row_linkV_lo mg d r u m v f _ hi q s (G _ hi Lo Hi) Um Q H).
Qed.
Fixpoint linksAt (mg:Z) (P:nat) (f:gfront) (ws:list rowD) (fs:list gfront) : Prop := match ws,fs with
 | [],[] => True
 | w::ws',f'::fs' => (let '(d,_,_,_,_):=w in dP d=P) /\ linkAt mg w f f' /\ linksAt (mg+1)%Z (Pnx P) f' ws' fs'
 | _,_ => False end.
Theorem links_ok ws : forall fs mg P f lo hi, linksAt mg P f ws fs -> liftP (length ws) P+39<=lo -> hi+rowsGrow ws+4<=limit P -> linkOK mg P f (List.last fs f) lo hi ws.
Proof.
 induction ws as [|w ws IH];intros fs mg P f lo hi A Lo Hi.
 - destruct fs;[|destruct A]. exact (lin3xb7_link.link_rows mg P f lo hi [] I).
 - destruct fs as [|f' fs];[destruct A|]. destruct w as [[[[d r] u] m] v]. cbn [linksAt] in A. destruct A as (EP & One & Rest). subst P.
   cbn [length lin3f27_fold.liftP lin3f27_fold.rowsGrow] in Lo,Hi. rewrite lin3i48_level.last_cons.
   apply One;[pose proof (lin3i49_form.lift_le (length ws) (Pnx (dP d)));lia|lia|]. apply IH;[exact Rest|exact Lo|].
   pose proof (lin3i49_form.limit_mono (dP d) (Pnx (dP d)) ltac:(unfold Pnx;lia)). lia.
Qed.
Theorem all2_links ws : forall fs mg P f, lin3w03_size.rowsAll2 mg P f ws fs -> linksAt mg P f ws fs.
Proof.
 induction ws as [|w ws IH];intros [|f' fs] mg P f A;try (destruct w as [[[[d r] u] m] v]);try exact A;try (destruct A;fail).
 cbn [lin3w03_size.rowsAll2] in A. destruct A as (EP & G & Fr & Rest). subst P. cbn [linksAt].
 split;[reflexivity|]. split;[exact (free_link mg (d,r,u,m,v) f f' (conj G Fr))|exact (IH _ _ _ _ Rest)].
Qed.
(* a tall row, from the facts lin3f59_rows.basicRow holds of every generated row *)
Theorem tall_link_lean k i mg d r u m (fr:lin3f27_link.front) j s :
 7<=k -> i<=k -> dlam d=lamT i -> dP d=PL k (S i) -> lin3f59_rows.basicRow (d,r,u,m,lin3e729_caller.returnFields d r u) ->
 lin3e318_three.rapid d -> lin3e695_turn.markedFrom d r u -> (lin3f56_lean.clearOK d r u /\ lin3f27_link.paidOK d r u /\ lin3f27_link.midOK d r u /\ lin3f27_link.leanOK d r u) -> u<m -> (tollL (dP d)<=rowPrice d r u)%Z -> (valueAt d r (m-1) 0<=APz (dP d))%Z ->
 s<=3 -> u=lin3e565_seed.thirdDate j+s -> rOK mg -> rOK (mg+1) -> linkAt mg (d,r,u,m,lin3e729_caller.returnFields d r u) (fr,3) (lin3w12_rowg.frontOf s,3).
Proof.
 intros K I El Ep B Ra Mk Lean Um Tl Zr S3 Es R0 R1. pose proof B as (_ & R & Pl & _ & Lu & _).
 destruct (lin3w12_rowg.slot_any d r j s u R (proj1 (proj2 Pl)) ltac:(rewrite El;apply lin3e40_w4.lamT_ge) S3 Es (fun a A=>lin3i12_fee.basic_early _ _ _ _ _ a B A)) as (Bg & Fb).
 assert (U9:9<=u) by (rewrite Es;unfold lin3e565_seed.thirdDate;lia).
 apply guard_link;[exact Um|exact Fb|]. intros lo hi Lo Hi.
 exact (tall_guard_lean d r i u m Pl El Ra Lu Mk Tl (lin3i17_zone.cut_gaps d r u m _ B ltac:(lia)) ltac:(lia) Um Zr k mg _ fr lo hi K I Ep Lean R0 R1 Bg Lo ltac:(lia)).
Qed.
Theorem tall_link k i mg d r u m (fr:lin3f27_link.front) j s :
 7<=k -> i<=k -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) -> lin3f59_rows.basicRow (d,r,u,m,lin3e729_caller.returnFields d r u) ->
 lin3e318_three.rapid d -> lin3e695_turn.markedFrom d r u -> 2*(8*k+64+8*i)<=u -> u<m -> (tollL (dP d)<=rowPrice d r u)%Z -> (valueAt d r (m-1) 0<=APz (dP d))%Z ->
 s<=3 -> u=lin3e565_seed.thirdDate j+s -> rOK mg -> rOK (mg+1) -> linkAt mg (d,r,u,m,lin3e729_caller.returnFields d r u) (fr,3) (lin3w12_rowg.frontOf s,3).
Proof.
 intros K I El Ek Ep B Ra Mk Ub Um Tl Zr S3 Es R0 R1.
 exact (tall_link_lean k i mg d r u m fr j s K I El Ep B Ra Mk (lin3i43_lean.lean_any d r k i u K I Ep El Ek (proj1 (proj2 (proj2 B))) Ra Ub) Um Tl Zr S3 Es R0 R1).
Qed.
