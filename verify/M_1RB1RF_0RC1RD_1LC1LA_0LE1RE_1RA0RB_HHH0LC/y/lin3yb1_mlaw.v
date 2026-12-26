(* lin3yb1_mlaw (stage lin3yb1): THE LINE STEP WITH A LARGER BOTTOM.  At t = 3 the bottom of the root row left by a missed contact lifts the register by up to 4 P + 13, the size lin3ya7_step gives a root row (rowGrow) has 3 P + 10 there.
   rootLawX    : lin3ya7_step.rootLaw with the foot allowed slack = P + 3 more; foot_read: any reading lin3yb1_mread.readAt is such a foot.
   line_sweepX, line_stepX, exit_restX : copies of line_sweep, line_step (lin3ya7_step) and exit_rest (lin3ya7_rest), growth + slack.
   step_ofX    : lin3yb1_line.step_of for rootLawX; the rows are asked for five visits later, which pays the slack.
   Made by work/lin3yb1/gen_law.py.  No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool Znumtheory Zpow_facts Lia.
From L3 Require lin3e9_unit lin3e227_upper lin3e257_measured lin3e259_index lin3e573_order lin3e584_row lin3e659_bound lin3e714_train lin3e716_iter lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i39_rows lin3i42_link lin3i43_size lin3v05_band lin3v06_coarse lin3i48_shape lin3i49_form lin3ex6_open lin3e93_sweep lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3xs6_z_w03_size lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x03_mid lin3x03_tape lin3x07_site lin3xs6_z_x07_four lin3xs6_z_x07_short lin3xs6_z_x07_site lin3x10_leanroot lin3x11_line lin3x14_line lin3xs6_z_x14_line lin3x21_open lin3x31_empty lin3xs6_z_x31_line lin3x32_frame lin3x32_line lin3xb7_link lin3xs6_z_xb7_link lin3xg2_call lin3xs6_z_xg2_kind lin3xs8_lband lin3xs6_z_x14_guard lin3xe1_wire lin3ya0_width lin3ya0_z_xg2_level lin3xs6_z_ex6u_base lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_roots.
From L3 Require lin3yb1_mread lin3yb1_line lin3v06_coarse.
From L3 Require lin3e9_unit lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e38_fin lin3e395_band lin3e573_order lin3e570_row lin3e584_row lin3e594_prefix lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e664_solid lin3e675_zero lin3e695_base lin3e707_token lin3e714_train lin3e716_iter lin3e725_tag lin3e729_slots lin3e735_plain lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h70_root lin3h92_meter lin3h95_root lin3h95_scale lin3h97_row lin3xs6_z_h97_link lin3i03_meter lin3i38_root lin3i42_end lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i43_root lin3xs6_z_i44_tape lin3i48_shape lin3i49_form lin3v13_scan lin3xs6_z_v13_link lin3v13_link lin3v20_mid lin3w03_size lin3xs6_z_w03_size lin3w09_root lin3xs6_z_x07_step lin3xs6_z_x11_rowm lin3x11_rowm lin3xs6_z_x11_step lin3xs6_z_x14_guard lin3x29_debris lin3xs6_z_x29_debris lin3xb7_link lin3xs6_z_xb7_link lin3xg2_call lin3ya0_z_xg2_sweep lin3x21_open lin3ex6_open lin3v05_end lin3xs6_z_x07_four lin3xs6_z_x07_short lin3xs6_z_x31_line lin3xs6_z_x14_line lin3ya0_z_exe_zline lin3i22_rear lin3v23_chain lin3v23_low lin3v19_floor lin3ya7_exit.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3ya7_exit.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
From L3 Require Import lin3ya7_step.
Definition slack (n:nat) : nat := upperP (level n)+3.
Definition footConcX n CR h (Br:list run->list run) (f:lin3i42_link.gfront) mm q s : Prop :=
 exists obj len e q',lin3i03_meter.StepM s obj len e /\ lin3xs6_z_i42_link.stateG 10 (Pnx (upn n)) f q' e /\
  q<=q'+1 /\ q'<=q+rowGrow (d0 n) (r0 n) CR mm+slack n /\ q+(mm-CR)*(upn n+3)<=q'+1 /\
  forall T,den (rearAfter (d0 n) (r0 n) CR h (mm-CR) (Br T)) 0inf=obj (den T 0inf).
Definition rootFootX (n CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop := forall mm fr lo hi q s,
 CR<mm -> fr<>FV -> lin3xs6_z_x11_rowm.rowGuardM 9 (d0 n) (r0 n) CR h mm (fr,3) lo hi -> lo<=q -> q+slack n<=hi ->
 lin3xs6_z_h97_link.frontS 9 (upn n) fr (q+savedAt n CR h mm) s -> footConcX n CR h Br f mm q s.
Definition rootLawX (n m CR h:nat) (Br:list run->list run) (f:lin3i42_link.gfront) : Prop :=
 readyAt n CR h /\ h<=CR/2+1 /\ lin3e725_tag.pricesFit (d0 n) (r0 n) CR h /\
 (forall FbN ws X c,lin3w09_root.callEnd n m FbN ws X c -> exists c1,c -[tm]->* c1 /\ refusedAt n CR h (Br (rowsRuns ws X)) FbN c1) /\
 rootFootX n CR h Br f.
Theorem foot_read n CR h Br f gr : h<=CR/2 -> lin3yb1_mread.readAt (upn n) Br f gr -> 1<=gr<=4*upn n+13 -> rootFootX n CR h Br (f,3).
Proof.
 intros Hh Rd Gr mm fr lo hi q s Um Nf G Lo Hi F. unfold footConcX,slack in *. unfold lin3xs6_z_x11_rowm.rowGuardM,lin3f27_link.rowGrow in *. unfold savedAt in F.
 cbv zeta in G. change (dP (d0 n)) with (upn n) in *. set (d:=d0 n) in *. set (r:=r0 n) in *.
 remember (mm-CR) as t eqn:Et. destruct t as [|a];[exfalso;lia|].
 change (savedCount d r CR (CR/2) (S a)) with (savedCount d r CR h (S a)) in *. set (sc:=savedCount d r CR h (S a)) in *.
 destruct G as (_ & _ & L & Ok & Gd & _ & _ & _ & L1 & H1). change (Z.to_nat (9-536870912)) with 0 in L1.
 assert (HP:upn n<=Pnx (upn n)) by (unfold Pnx;clear;lia).
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:lin3xs6_z_e727_six.funding 9 fb (upn n) (q+sc) 3 s) by (unfold fb,lin3xs6_z_h97_link.frontS in *;destruct fr;[exact F|exact F|congruence]).
 destruct (lin3xs6_z_v13_scan.rewind_v d r CR (Ok ltac:(lia)) 9%Z CR h (S a) ltac:(lia) (le_n _) Gd fb (q+sc) s ltac:(lia)
   ltac:(change (dP d) with (upn n);fold sc;clear - H1 Hh Hi;lia) M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & Sz & D1).
 change (dP d) with (upn n) in M1,Sz. fold sc in Sz.
 assert (Ar:lin3ya8_z_xu3_core.frontX 1 9 (upn n) y1 e1).
 { unfold lin3ya8_z_xu3_core.frontX. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r CR h)%bool;cbn [lin3xs6_z_v13_scan.endF] in M1;[right|left];exact M1. }
 destruct (Rd y1 e1 ltac:(clear - Sz Lo L1;lia) ltac:(clear - Sz H1 Hh Hi;lia) Ar) as (o2 & l2 & e2 & Run2 & M2 & D2).
 do 3 eexists. exists (y1+gr).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[exact M2|].
 split;[clear - Sz;lia|]. split;[clear - Sz Gr Hh;lia|]. split;[clear - Sz;lia|].
 intro T. rewrite D1,D2. reflexivity.
Qed.
Definition rowsKX (n z CR mm qe:nat) (f:lin3i42_link.gfront) (RowsP:list lin3f27_fold.rowD->Prop) : Prop := forall wz,RowsP wz ->
 length wz=3+z /\ winOK n z CR mm qe (rowsGrow wz+(rowGrow (d0 n) (r0 n) CR mm+slack n)) /\
 exists bb,lin3xs6_z_xb7_link.linkOK 10 (Pnx (upn n)) f (F1,bb) (qe-(2*(3+z)+1)) (qe+(rowGrow (d0 n) (r0 n) CR mm+slack n)) wz.
Theorem line_sweepX n m z CR h Br f L fr qe RowsP : level n=z+7 -> 2*(8*level n+64)<=CR -> CR<=L ->
 (valueAt (d0 n) (r0 n) L 0<=lin3e9_unit.AP (upn n))%Z ->
 rootLawX n m CR h Br f -> lineExit n (S L) fr qe -> fr<>FV -> rowsKX n z CR (S L) qe f RowsP ->
 lin3xs6_z_x11_step.sweepOK n m z RowsP.
Proof.
 intros Kz Big Late Zero (RR & Hh & Tags & Way & Foot) Ex Nf RK. assert (K:7<=level n) by (clear - Kz;lia).
 unfold lin3xs6_z_x11_step.sweepOK. intros FbN ws l P0 zn R c CE Pz Rw.
 set (wz:=ws++lin3i42_end.tieRows l zn) in *. destruct (RK wz Rw) as (Len & (Fl & Lw & Hh1 & Hc) & bb & Lk). cbv zeta in Fl,Lw,Hh1. split;[exact Len|].
 set (gr:=rowGrow (d0 n) (r0 n) CR (S L)) in *. set (sl:=slack n) in *.
 pose proof (lin3w03_size.root_floor (level n) z) as Rf0.
 assert (Lo:Pnx (upn n)+39<=qe) by (revert Fl Rf0;generalize (topT n z) qe (Pnx (upn n));clear;intros;lia).
 assert (Hi:qe+sl+gr+3<=limit (upn n)) by (revert Hc;generalize qe gr sl (rowsGrow wz) (limit (upn n));clear;intros;lia).
 destruct (guard_any n CR h L K RR Tags Late Zero Big fr qe (qe+sl) Nf Lo Hi) as (Gd & Pos & Pf).
 assert (Sg:savedAt n CR h (S L)+1<=gr).
 { unfold savedAt,gr,lin3f27_link.rowGrow. replace (S L-CR) with (S (L-CR)) by (clear - Late;lia). cbn [lin3e716_iter.savedCount].
   change (dP (d0 n)) with (upn n). generalize (S (L-CR)*(upn n+3)). intro. clear. lia. }
 destruct (Way FbN ws (runsZ P0 zn R) c CE) as (c1 & Run0 & Ref).
 rewrite (lin3i42_end.tie_runs l P0 zn R Pz),<-lin3i42_end.runs_app in Ref. fold wz in Ref.
 destruct (Ex CR h _ RR Big Pos Pf ltac:(revert Lo;unfold upperP,Pnx;clear;intros;lia) ltac:(clear - Hi Sg;lia) FbN c1 Ref) as (mid & Run1 & At).
 set (X:=runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) zn) R) in *.
 set (Qe:=fun e:lin3e93_sweep.sst=>exists q2,2*topT n z<=q2<=16*topT n z /\
   lin3xs6_z_i42_link.stateG (10+Z.of_nat (length wz)) (lin3f27_fold.liftP (length wz) (Pnx (upn n))) (F1,bb) q2 e).
 unfold rearAt in At.
 match type of At with lin3i03_meter.metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,lin3xs6_z_h97_link.frontS 9 (upn n) fr (qe+savedAt n CR h (S L)) s -> exists ob len e,lin3i03_meter.StepM s ob len e /\ Qe e /\
    den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   destruct (Foot (S L) fr qe (qe+sl) qe s ltac:(clear - Late;lia) Nf Gd (le_n _) (le_n _) F) as (o1 & l1 & e1 & q1 & Run2 & M1 & W1 & W1' & V1 & D1).
   fold gr sl in W1'.
   destruct (Lk q1 e1 ltac:(rewrite Len;clear - W1 W1' Fl;lia) M1) as (o2 & l2 & e2 & q2 & Run3 & M2 & W2 & W2' & V2 & D2).
   do 2 eexists. exists e2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run2 Run3)|]. split.
   - exists q2. split;[|exact M2]. rewrite Len in W2,V2. revert Lw Hh1 W1 W1' V1 W2 W2' V2.
     generalize (topT n z) ((S L-CR)*(upn n+3)) (lin3i42_low.rowsLowG wz) (rowsGrow wz). clear. intros. lia.
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (lin3i03_meter.met_step _ _ _ Qe _ (den X) mid St At) as (dst & Run & (e & W & G0 & t & (q2 & B1 & Fe) & Rp & Ec & Mt)).
 exists dst,q2,bb. split;[exact (evstep_trans _ _ _ _ Run0 (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run1) Run))|].
 split;[exact B1|]. exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
Theorem line_stepX lowa lowb n0 z hh rc cb m j lc lt qs hc P g ws CR h Br f L fr qe (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z ->
 lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 9<=S k<=S k -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> lin3ex6_open.openReady (S k) ->
 lin3xg2_call.midOrbitG (S n) m j lc lt qs hc P g ws ->
 2*(8*S k+64)<=CR -> CR<=L -> (valueAt (d0 (S n)) (r0 (S n)) L 0<=lin3e9_unit.AP (upn (S n)))%Z ->
 rootLawX (S n) m CR h Br f -> lineExit (S n) (S L) fr qe -> fr<>FV -> rowsKX (S n) (S z) CR (S L) qe f (lin3v20_mid.midRows lt qs ws) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n) (S (S z)) false (lin3v05_end.Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek K4 Z1 Zc Hand K17 J Cert Lf Orb Big Late Zero RL Ex Nf RK Start Run Out.
 refine (lin3ya0_z_xg2_sweep.pair_step_lowS lowa lowb n0 z hh rc cb m j lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 J Cert Lf Orb _ Start Run Out).
 refine (line_sweepX (S n) m (S z) CR h Br f L fr qe _ _ Big Late Zero RL Ex Nf RK).
 change (level (S n)) with (S k). clear - Ek. lia.
Qed.
From L3 Require Import lin3ya0_free.
Theorem exit_restX z m CR h Br f QE fr qe (src dst0:Q*tape) : let N:=S (S (S (S z))) in
 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> 2*(8*level N+64)<=CR -> CR<=QE -> (valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upn N))%Z ->
 rootLawX N m CR h Br (f,3) -> lineExit N (S QE) fr qe -> fr<>FV ->
 (exists lc lt qs hc P g ws all,lin3xg2_call.midOrbitG N m 80 lc lt qs hc P g ws /\ (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) /\ length all=N /\ winOK N (S z) CR (S QE) qe (rowsGrow all+(rowGrow (d0 N) (r0 N) CR (S QE)+slack N)) /\
  (forall lo hi,Z.to_nat (10+Z.of_nat (length all)-536870912)+(lin3f27_fold.liftP (length all) (Pnx (upn N))+39)<=lo -> hi+rowsGrow all+4<=limit (Pnx (upn N)) -> lin3xs6_z_xb7_link.linkOK 10 (Pnx (upn N)) (f,3) (F1,3) lo hi all)) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (S (S (S z))) z dst0 -> exists dst,src -[tm]->+ dst /\ entryF N (S (S z)) dst.
Proof.
 intros N Z1 K9 K41 Lf Big Late Zero RL Ex Nf (lc & lt & qs & hc & P & g & ws & all & Orb & Sh & Len & Win & Lk) Start Run En. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (Ek:level (S (S (S z)))=z+7) by (unfold level;clear;lia). assert (EN:level N=S z+7) by (unfold N,level;clear;lia).
 assert (K4:level (S (S (S z))) mod 4=0).
 { change (level N) with (S (level (S (S (S z))))) in K41. revert K41. generalize (level (S (S (S z)))). clear. intros k H. pose proof (Nat.div_mod k 4 ltac:(discriminate)). pose proof (Nat.div_mod (S k) 4 ltac:(discriminate)). pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)). lia. }
 refine (line_stepX lowa lowb (S (S z)) z hh rc cb m 80 lc lt qs hc P g ws CR h Br (f,3) QE fr qe src dst0 Ek K4 Z1 (Z.le_refl _) Hand (conj K9 (le_n _)) I I Lf Orb Big Late Zero RL Ex Nf _ Start Run Out).
 intros wz M. rewrite (Sh wz M). split;[exact Len|]. split;[exact Win|]. exists 3. destruct Win as (Fl & _ & _ & Hc). cbv zeta in Fl. apply Lk.
 - rewrite Len. pose proof (lin3i48_shape.scale_top (level N) (S z)) as St. change (3+S z) with N in St. rewrite St.
   assert (EZ:Z.of_nat N=(4+Z.of_nat z)%Z) by (unfold N;clear;lia). assert (EZ2:Z.of_nat (S z)=(1+Z.of_nat z)%Z) by (clear;lia). rewrite EZ. rewrite EZ2 in Fl.
   revert Fl. change (dP (lin3e584_row.profile (level N) (S (S z)))) with (topT N (S z)). generalize (topT N (S z)) qe. clear. intros. lia.
 - pose proof (lin3i49_form.limit_mono (upn N) (Pnx (upn N)) ltac:(clear;unfold Pnx;generalize (upn N);intro;lia)) as Lm. revert Hc Lm. change (S (S (S (S z)))) with N.
   generalize qe (limit (upn N)) (limit (Pnx (upn N))) (rowsGrow all) (rowGrow (d0 N) (r0 N) CR (S QE)) (slack N). clear. intros. lia.
Qed.
(* five visits later the root row has grown by more than one bottom *)
Lemma grow_later n CR h L : readyAt n CR h -> CR<=L -> S L<=2*upn n -> rowGrow (d0 n) (r0 n) CR (S L)+(3*upn n+10)<=rowGrow (d0 n) (r0 n) CR (S (5+L)).
Proof.
 intros RR Late Q2. pose proof (lin3ya7_rest.saved_le n CR h (S L-CR) RR) as A. unfold lin3f27_link.rowGrow. change (dP (d0 n)) with (upn n).
 change (savedCount (d0 n) (r0 n) CR (CR/2) (S L-CR)) with (savedCount (d0 n) (r0 n) CR (CR/2) (S L-CR)).
 replace (S (5+L)-CR) with (5+(S L-CR)) by lia. rewrite (Nat.mul_add_distr_r 5 (S L-CR)).
 assert (E:savedCount (d0 n) (r0 n) CR (CR/2) (S L-CR)=savedCount (d0 n) (r0 n) CR h (S L-CR)) by (replace (S L-CR) with (S (L-CR)) by lia;reflexivity). rewrite E.
 generalize dependent (savedCount (d0 n) (r0 n) CR h (S L-CR)). intros. lia.
Qed.
Theorem step_ofX N z m CR QE h Br f fr qe : N=S (S (S (S z))) -> 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> 2*(8*level N+64)<=CR -> CR<=QE -> S QE<=2*upn N ->
 (valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upn N))%Z -> rootLawX N m CR h Br (f,3) -> lineExit N (S QE) fr qe -> fr<>FV ->
 lin3ya7_rest.rowsGiven N m CR (5+QE) -> (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE)<=8*topT N (S z) -> winOK N (S z) CR (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE))) ->
 lin3ya7_rest.stepFrom N.
Proof.
 intros EN Z1 K9 K41 Lf Big Late Q2 Zero RL Ex Nf (lc & lt & qs & hc & P & g & ws & all & Orb & Sh & Len & Gr & Lk) Win src dst0 Start Run En. subst N.
 change (lin3x32_frame.lineEntry (S (S (S z))) (z-0) dst0) in En. rewrite Nat.sub_0_r in En.
 refine (exit_restX z m CR h Br f QE fr qe src dst0 Z1 K9 K41 Lf Big Late Zero RL Ex Nf _ Start Run En).
 do 8 eexists. split;[exact Orb|]. split;[exact Sh|]. split;[exact Len|]. split;[|intros lo hi;exact (Lk f lo hi)].
 set (N:=S (S (S (S z)))) in *. pose proof (grow_later N CR h QE (proj1 RL) Late Q2) as G5.
 set (dum:=((d0 N,r0 N,0,0,(0,0%N,None,None)):lin3f27_fold.rowD)).
 assert (Ed:rowsGrow (dum::all)=3*upn N+10+rowsGrow all).
 { unfold dum. cbn [lin3f27_fold.rowsGrow]. unfold lin3f27_link.rowGrow. rewrite Nat.sub_0_r. cbn [lin3e716_iter.savedCount]. change (dP (d0 N)) with (upn N). change (0/2) with 0. lia. }
 change (N-2) with (S (S z)) in Gr. pose proof (Win (dum::all) ltac:(rewrite Ed;clear - Gr G5;lia)) as W. rewrite Ed in W.
 unfold winOK,slack in *. cbv zeta in *. clear - W. lia.
Qed.
