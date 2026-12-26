(* lin3xy2_step (stage lin3xy2), written by work/lin3xy2/gen_step2.py from lin3ya7_step, lin3ya7_rest.exit_rest, lin3yb1_line.step_of: ONE LINE STEP WITH THE ROWS AS A MAP of the free tail, so that a row need not be a ledger row.
   rootLawM : a root law with the word before (M) and after (M1) the root's own visits; law_map: every root law is one.  step_ofM : root law + rowsGivenM + exit -> the level step.
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3e9_unit lin3e227_upper lin3e257_measured lin3e259_index lin3e573_order lin3e584_row lin3e659_bound lin3e714_train lin3e716_iter lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i39_rows lin3i42_link lin3i43_size lin3v05_band lin3v06_coarse lin3i48_shape lin3i49_form lin3ex6_open lin3e93_sweep lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3xs6_z_w03_size lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x03_mid lin3x03_tape lin3x07_site lin3xs6_z_x07_four lin3xs6_z_x07_short lin3xs6_z_x07_site lin3x10_leanroot lin3x11_line lin3x14_line lin3xs6_z_x14_line lin3x21_open lin3x31_empty lin3xs6_z_x31_line lin3x32_frame lin3x32_line lin3xb7_link lin3xs6_z_xb7_link lin3xg2_call lin3xs6_z_xg2_kind lin3xs8_lband lin3xs6_z_x14_guard lin3xe1_wire lin3ya0_width lin3ya0_z_xg2_level lin3xs6_z_ex6u_base lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_roots.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3y01h_cap lin3ex6u_base lin3xg2_level lin3ya0_free lin3ya3_line lin3ya3_lstop lin3ya7_exit lin3ya7_step lin3ya7_roots.
Import ListNotations.
From L3 Require Import lin3ya7_step lin3xy2_mid lin3xy2_sweep.
From L3 Require lin3ya8_z_xv4_link lin3ya7_rest lin3x32_frame lin3xs6_z_x11_step.
From L3 Require Import lin3b2_rle.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation QLn n := (lastTurnL (level n)).
Local Notation qeShort := lin3xs6_z_x07_short.qeShort.
Local Notation qeLift := lin3xs6_z_x07_four.qeLift.
Local Notation u4 n := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lastTurnL (level n)))))))).
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
(* INTERFACE, root side: M = the word the call leaves, M1 = the word after the root's own visits (the same, or row two visited once more) *)
Definition rootLawM (n m CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) (M M1:list run->list run) : Prop :=
 readyAt n CR h /\ h<=CR/2+1 /\ lin3e725_tag.pricesFit (d0 n) (r0 n) CR h /\
 (forall FbN X c,lin3w09_root.callEnd n m FbN [] (M X) c -> exists c1,c -[tm]->* c1 /\ refusedAt n CR h (Br (M1 X)) FbN c1) /\
 rootFoot n CR h Br f.
Theorem law_map n m CR h Br f M : rootLaw n m CR h Br f -> rootLawM n m CR h Br f M M.
Proof. intros (A & B & C & W & F). split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[|exact F]. intros FbN X c H. exact (W FbN [] (M X) c H). Qed.
(* INTERFACE, row side: the walk of all the rows, tied rows tz last *)
Definition rowsKM (n z CR mm qe:nat) (f:lin3i42_link.gfront) (g:nat) (B:list run->list run) (RowsP:list lin3f27_fold.rowD->Prop) : Prop := forall tz,RowsP tz ->
 winOK n z CR mm qe (g+rowGrow (d0 n) (r0 n) CR mm) /\
 exists bb,lin3ya8_z_xv4_link.walkB 10 (Pnx (upn n)) f (F1,bb) (qe-(2*(3+z)+1)) (qe+rowGrow (d0 n) (r0 n) CR mm) g (3+z) (fun X=>B (rowsRuns tz X)).
Lemma walk_ext mg P f f' lo hi g n B B' : (forall X,B' X=B X) -> lin3ya8_z_xv4_link.walkB mg P f f' lo hi g n B -> lin3ya8_z_xv4_link.walkB mg P f f' lo hi g n B'.
Proof. intros E W q s Q St. destruct (W q s Q St) as (o & l & e & q' & Run & M & A & A' & D). exists o,l,e,q'. split;[exact Run|]. split;[exact M|]. split;[exact A|]. split;[exact A'|]. intro T. rewrite E. exact (D T). Qed.
Theorem sweep_ofM n m z CR h Br f L fr qe g B B1 RowsP : level n=z+7 -> 2*(8*level n+64)<=CR -> CR<=L ->
 (valueAt (d0 n) (r0 n) L 0<=lin3e9_unit.AP (upn n))%Z ->
 rootLawM n m CR h Br f B B1 -> lineExit n (S L) fr qe -> fr<>FV -> rowsKM n z CR (S L) qe f g B1 RowsP ->
 sweepM n m z B RowsP.
Proof.
 intros Kz Big Late Zero (RR & Hh & Tags & Way & Foot) Ex Nf RK. assert (K:7<=level n) by (clear - Kz;lia).
 unfold sweepM. intros FbN l P0 zn R c CE Pz Rw.
 set (tz:=lin3i42_end.tieRows l zn) in *. destruct (RK tz Rw) as ((Fl & Lw & Hh1 & Hc) & bb & Lk). cbv zeta in Fl,Lw,Hh1. set (len0:=3+z) in *. assert (Len:len0=3+z) by reflexivity.
 set (gr:=rowGrow (d0 n) (r0 n) CR (S L)) in *.
 pose proof (lin3w03_size.root_floor (level n) z) as Rf0.
 assert (Lo:Pnx (upn n)+39<=qe) by (revert Fl Rf0;generalize (topT n z) qe (Pnx (upn n));clear;intros;lia).
 assert (Hi:qe+gr+3<=limit (upn n)) by (revert Hc;generalize qe gr g (limit (upn n));clear;intros;lia).
 destruct (guard_any n CR h L K RR Tags Late Zero Big fr qe qe Nf Lo Hi) as (Gd & Pos & Pf).
 assert (Sg:savedAt n CR h (S L)+1<=gr).
 { unfold savedAt,gr,lin3f27_link.rowGrow. replace (S L-CR) with (S (L-CR)) by (clear - Late;lia). cbn [lin3e716_iter.savedCount].
   change (dP (d0 n)) with (upn n). generalize (S (L-CR)*(upn n+3)). intro. clear. lia. }
 destruct (Way FbN (runsZ P0 zn R) c CE) as (c1 & Run0 & Ref).
 rewrite (lin3i42_end.tie_runs l P0 zn R Pz) in Ref. fold tz in Ref.
 destruct (Ex CR h _ RR Big Pos Pf ltac:(revert Lo;unfold upperP,Pnx;clear;intros;lia) ltac:(clear - Hi Sg;lia) FbN c1 Ref) as (mid & Run1 & At).
 set (X:=runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) zn) R) in *.
 set (Qe:=fun e:lin3e93_sweep.sst=>exists q2,2*topT n z<=q2<=16*topT n z /\
   lin3xs6_z_i42_link.stateG (10+Z.of_nat len0) (lin3f27_fold.liftP len0 (Pnx (upn n))) (F1,bb) q2 e).
 unfold rearAt in At.
 match type of At with lin3i03_meter.metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,lin3xs6_z_h97_link.frontS 9 (upn n) fr (qe+savedAt n CR h (S L)) s -> exists ob len e,lin3i03_meter.StepM s ob len e /\ Qe e /\
    den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   destruct (Foot (S L) fr qe qe qe s ltac:(clear - Late;lia) Nf Gd ltac:(clear;lia) F) as (o1 & l1 & e1 & q1 & Run2 & M1 & W1 & W1' & V1 & D1).
   fold gr in W1'.
   destruct (Lk q1 e1 ltac:(unfold len0;clear - W1 W1' Fl;lia) M1) as (o2 & l2 & e2 & q2 & Run3 & M2 & W2 & W2' & D2).
   do 2 eexists. exists e2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run2 Run3)|]. split.
   - exists q2. split;[|exact M2]. unfold len0 in W2. revert Lw Hh1 W1 W1' V1 W2 W2'.
     generalize (topT n z) ((S L-CR)*(upn n+3)) g. clear. intros. lia.
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (lin3i03_meter.met_step _ _ _ Qe _ (den X) mid St At) as (dst & Run & (e & W & G0 & t & (q2 & Hq2 & Fe) & Rp & Ec & Mt)).
 exists dst,q2,bb. split;[exact (evstep_trans _ _ _ _ Run0 (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run1) Run))|].
 split;[exact Hq2|]. exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
Theorem line_stepM lowa lowb n0 z hh rc cb m j lc lt qs hc P g B CR h Br f gr B1 L fr qe (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> lin3ex6_open.openReady (S k) ->
 midOrbitM (S n) m j lc lt qs hc P g B ->
 2*(8*S k+64)<=CR -> CR<=L -> (valueAt (d0 (S n)) (r0 (S n)) L 0<=lin3e9_unit.AP (upn (S n)))%Z ->
 rootLawM (S n) m CR h Br f B B1 -> lineExit (S n) (S L) fr qe -> fr<>FV -> rowsKM (S n) (S z) CR (S L) qe f gr B1 (midT lt qs) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n) (S (S z)) false (lin3v05_end.Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc Hand K17 J Cert Lf Orb Big Late Zero RL Ex Nf RK Start Run Out.
 refine (pair_step_lowSM lowa lowb n0 z hh rc cb m j lc lt qs hc P g B src dst0 Ek K4 Z1 Zc Hand K17 J Cert Lf Orb _ Start Run Out).
 refine (sweep_ofM (S n) m (S z) CR h Br f L fr qe gr B B1 _ _ Big Late Zero RL Ex Nf RK).
 change (level (S n)) with (S k). clear - Ek. lia.
Qed.
Theorem exit_restM z m CR h Br f gr B1 QE fr qe (src dst0:Q*tape) : let N:=S (S (S (S z))) in
 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> 2*(8*level N+64)<=CR -> CR<=QE -> (valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upn N))%Z ->
 lineExit N (S QE) fr qe -> fr<>FV ->
 (exists lc lt qs hc P g B ts Bt,midOrbitM N m 80 lc lt qs hc P g B /\ rootLawM N m CR h Br (f,3) B B1 /\ (forall tz,midT lt qs tz -> tz=ts) /\ (forall X,B1 (rowsRuns ts X)=Bt X) /\ winOK N (S z) CR (S QE) qe (gr+rowGrow (d0 N) (r0 N) CR (S QE)) /\
  (forall lo hi,Z.to_nat (10+Z.of_nat N-536870912)+(lin3f27_fold.liftP N (Pnx (upn N))+39)<=lo -> hi+gr+4<=limit (Pnx (upn N)) -> lin3ya8_z_xv4_link.walkB 10 (Pnx (upn N)) (f,3) (F1,3) lo hi gr N Bt)) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (S (S (S z))) z dst0 -> exists dst,src -[tm]->+ dst /\ entryF N (S (S z)) dst.
Proof.
 intros N Z1 K9 K41 Lf Big Late Zero Ex Nf (lc & lt & qs & hc & P & g & B & ts & Bt & Orb & RL & Sh & EB & Win & Lk) Start Run En. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (Ek:level (S (S (S z)))=z+7) by (unfold level;clear;lia). assert (EN:level N=S z+7) by (unfold N,level;clear;lia).
 assert (K4:level (S (S (S z))) mod 4=0).
 { change (level N) with (S (level (S (S (S z))))) in K41. revert K41. generalize (level (S (S (S z)))). clear. intros k H. pose proof (Nat.div_mod k 4 ltac:(discriminate)). pose proof (Nat.div_mod (S k) 4 ltac:(discriminate)). pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)). lia. }
 refine (line_stepM lowa lowb (S (S z)) z hh rc cb m 80 lc lt qs hc P g B CR h Br (f,3) gr B1 QE fr qe src dst0 Ek K4 Z1 (Z.le_refl _) Hand (conj K9 (le_n _)) I I Lf Orb Big Late Zero RL Ex Nf _ Start Run Out).
 intros tz M. rewrite (Sh tz M). split;[exact Win|]. exists 3. destruct Win as (Fl & _ & _ & Hc). cbv zeta in Fl. apply (walk_ext _ _ _ _ _ _ _ _ Bt);[exact EB|]. change (3+S z) with N. apply Lk.
 - pose proof (lin3i48_shape.scale_top (level N) (S z)) as St. change (3+S z) with N in St. rewrite St.
   assert (EZ:Z.of_nat N=(4+Z.of_nat z)%Z) by (unfold N;clear;lia). assert (EZ2:Z.of_nat (S z)=(1+Z.of_nat z)%Z) by (clear;lia). rewrite EZ. rewrite EZ2 in Fl.
   revert Fl. change (dP (lin3e584_row.profile (level N) (S (S z)))) with (topT N (S z)). generalize (topT N (S z)) qe. clear. intros. lia.
 - pose proof (lin3i49_form.limit_mono (upn N) (Pnx (upn N)) ltac:(clear;unfold Pnx;generalize (upn N);intro;lia)) as Lm. revert Hc Lm. change (S (S (S (S z)))) with N.
   generalize qe (limit (upn N)) (limit (Pnx (upn N))) gr (rowGrow (d0 N) (r0 N) CR (S QE)). clear. intros. lia.
Qed.
(* THE STEP FROM ROWS GIVEN AS A MAP.  rowsGivenM: the orbit, the word it leaves (B), the word after the root's visits (B1), the tied rows, growth gr and the walk from the front f0 to F1 *)
Definition rowsGivenM (N m CR QE:nat) (Ok:(list run->list run)->(list run->list run)->Prop) (Fr:lin3f27_link.front->Prop) : Prop := exists lc lt qs hc P g B B1 ts gr Bt,
 midOrbitM N m 80 lc lt qs hc P g B /\ Ok B B1 /\ (forall tz,midT lt qs tz -> tz=ts) /\ (forall X,B1 (rowsRuns ts X)=Bt X) /\
 ((exists gw,gr=rowsGrow gw) /\ gr+rowGrow (d0 N) (r0 N) CR (S QE)<=8*topT N (N-3)) /\
 (forall f0 lo hi,Fr f0 -> Z.to_nat (10+Z.of_nat N-536870912)+(lin3f27_fold.liftP N (Pnx (upn N))+39)<=lo -> hi+gr+4<=limit (Pnx (upn N)) ->
  lin3ya8_z_xv4_link.walkB 10 (Pnx (upn N)) (f0,3) (F1,3) lo hi gr N Bt).
Theorem step_ofM N z m CR QE QE' h Br f fr qe Ok (Fr:lin3f27_link.front->Prop) : N=S (S (S (S z))) -> 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> 2*(8*level N+64)<=CR -> CR<=QE ->
 (valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upn N))%Z -> (forall B B1,Ok B B1 -> rootLawM N m CR h Br (f,3) B B1) -> Fr f -> lineExit N (S QE) fr qe -> fr<>FV ->
 rowsGivenM N m CR QE' Ok Fr -> (forall gw,rowsGrow gw+rowGrow (d0 N) (r0 N) CR (S QE')<=8*topT N (S z) -> winOK N (S z) CR (S QE) qe (rowsGrow gw+rowGrow (d0 N) (r0 N) CR (S QE))) ->
 lin3ya7_rest.stepFrom N.
Proof.
 intros EN Z1 K9 K41 Lf Big Late Zero RL Ff Ex Nf (lc & lt & qs & hc & P & g & B & B1 & ts & gr & Bt & Orb & HO & Sh & EB & ((gw & ->) & Gr) & Lk) Win src dst0 Start Run En. subst N.
 change (lin3x32_frame.lineEntry (S (S (S z))) (z-0) dst0) in En. rewrite Nat.sub_0_r in En.
 refine (exit_restM z m CR h Br f (rowsGrow gw) B1 QE fr qe src dst0 Z1 K9 K41 Lf Big Late Zero Ex Nf _ Start Run En).
 do 9 eexists. split;[exact Orb|]. split;[exact (RL B B1 HO)|]. split;[exact Sh|]. split;[exact EB|]. split;[exact (Win _ Gr)|]. intros lo hi. exact (Lk f lo hi Ff).
Qed.
