From L3 Require lin3e134_tok lin3e221_blocks lin3e221_full lin3e257_budget lin3e257_measured lin3e259_index lin3e308_gate lin3e308_test lin3e368_origin lin3e395_band lin3e594_prefix lin3e659_bound lin3e664_solid lin3e672_lean lin3e695_base lin3e707_token lin3e716_iter lin3e716_rear lin3e716_turn lin3e729_slots lin3f27_fold lin3f27_link lin3h70_root lin3h92_meter lin3h94_tail lin3i38_kept lin3i39_rows lin3i47_metfront lin3v04_band lin3v20_room lin3v20_tail4 lin3x03_site lin3x07_cross lin3x07_fcap lin3x07_ffold lin3x07_fser lin3x07_ftail lin3x07_site.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e227_relay lin3h05_origin lin3e137_cnt lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section Four.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation mR := (lin3e259_index.markerAt 2 CR).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S (S (S kk)))).
Local Notation aa := (lin3h94_tail.trailIndexO ka true hh).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S kk))))).
Definition qeLift : nat := PK ka+4+u4*(PK ka+3)+S (S dd).
Definition fourLift : Prop := lin3x07_fcap.mergeLift ka jj dd.
Definition fourPrice : Prop :=
 lin3e221_full.mergeOK ka jj dd /\ lin3e221_full.mergeOK ka (jj+2) (S dd) /\ lin3e221_blocks.enables ka (jj+4) (S dd) /\
 lin3e221_blocks.enables ka (jj+6) (S (S dd)) /\
 (9*Yq ka (jj+6) (2+S (S dd))<=2^pK ka<=160*Yq ka (jj+6) (2+S (S dd)))%Z.
Lemma lift_arith a Y D : (1024<=a -> 0<=Y -> 9*Y<=a -> 3*D<=7680*(a*a*a*Y)+384*(a*a*Y) -> D<=20*(16*(a*a*a*a)))%Z.
Proof.
 intros A Y0 H E.
 assert (P2:(0<=a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia). assert (P3:(0<=a*a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H1:(a*a*a*(9*Y)<=a*a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (H2:(a*a*(9*Y)<=a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (H3:(a*a*a*1024<=a*a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;assumption).
 replace (a*a*a*(9*Y))%Z with (9*(a*a*a*Y))%Z in H1 by ring. replace (a*a*(9*Y))%Z with (9*(a*a*Y))%Z in H2 by ring.
 revert E H1 H2 H3 P3. generalize (a*a*a*Y)%Z,(a*a*Y)%Z,(a*a*a*a)%Z,(a*a*a)%Z. clear. intros. lia.
Qed.
Lemma lift_of_price : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> fourPrice -> fourLift.
Proof.
 intros K0 FD (A & B & C & D & Lo & Hi).
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+6) (S (S dd)) ltac:(clear;lia)) as V.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K0;lia) _ _ V) as E.
 assert (P0:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 split;[|split;[exact V|]].
 - split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact D|]. intro M.
   pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+6) (S (S dd)) ltac:(clear - K0;lia) V) M) as P.
   unfold lin3e308_gate.amount in P. clear - P Hi P0. lia.
 - destruct (lin3v04_band.deficit_Y ka (jj+6) (2+S (S dd)) ltac:(clear - K0;lia) ltac:(clear;lia) E) as (z & Z0 & Uz & H3 & ->).
   rewrite Z0 in Lo.
   pose proof (proj1 (lin3e134_tok.A_big ka ltac:(clear - K0;lia))) as Ab.
   pose proof (lin3e134_tok.u_le ka ltac:(clear - K0;lia)) as Ul.
   apply (lift_arith (2^pK ka) (5*z+2)).
   + clear - Ab. lia.
   + clear - Uz. lia.
   + exact Lo.
   + rewrite H3. pose proof (Z.mul_nonneg_nonneg (2^pK ka) (5*z+2) ltac:(clear - P0;lia) ltac:(clear - Uz;lia)) as Q1.
     clear - Q1 Ul Uz P0. idtac. lia.
Qed.
Hypothesis K : 7<=ka.
Hypothesis RD : lin3x07_site.rootDatesV n CR.
Lemma late_next : lin3x07_site.countV n CR (S (S QL))=lin3e659_bound.wideMarker d0 r0 (S QL).
Proof.
 pose proof RD as (_ & _ & _ & Late).
 unfold lin3x07_site.countV. replace (S (S QL)-CR) with (S (S QL-CR)) by (clear - Late;lia).
 cbn [lin3e716_iter.savedCount]. f_equal. clear - Late. lia.
Qed.
Lemma turns_four : ka mod 4=1 -> 9<=ka -> 4<=u4.
Proof.
 intros Irr K9.
 destruct (lin3v20_room.stop_room n Irr K9) as (_ & Lc & _ & Room2 & _).
 destruct (lin3v20_room.line_room n Irr K9) as (R1 & _). cbv zeta in R1.
 destruct (lin3v20_room.left_irr n Irr) as (Ev & _).
 assert (Cn:cntA (S n) true=lin3e137_cnt.kL (S n)-1) by (unfold cntA;rewrite Ev;reflexivity).
 assert (Ek:kk=16+4*QL) by (unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];clear;lia).
 destruct (lin3h94_tail.turns_specO true (S n) hh ltac:(clear - Room2;lia)) as (_ & E). rewrite Lc in E.
 clear - E R1 Cn Ek. lia.
Qed.
Lemma turns_four_even s : ka=4*s+5 -> 9<=ka -> Nat.even u4=Nat.even s.
Proof.
 intros EL K9.
 assert (Irr:ka mod 4=1) by (rewrite EL;replace (4*s+5) with (1+(s+1)*4) by (clear;lia);rewrite Nat.Div0.mod_add;reflexivity).
 destruct (lin3v20_room.stop_room n Irr K9) as (_ & Lc & _ & Room2 & _).
 pose proof (lin3v20_room.turns_parity n s EL K9) as T. cbv zeta in T.
 pose proof (turns_four Irr K9) as U4.
 destruct (lin3h94_tail.turns_specO true (S n) hh ltac:(clear - Room2;lia)) as (_ & E).
 destruct (lin3h94_tail.turns_specO true (S n) (S kk) ltac:(clear - Room2;lia)) as (_ & E1). rewrite Lc in E,E1.
 assert (X:lin3h94_tail.turnsLeftO true (S n) (S kk)=S (S (S u4))) by (clear - E E1 U4;lia).
 rewrite X in T. rewrite Nat.even_succ,Nat.odd_succ,Nat.even_succ,<-!Nat.negb_even in T. revert T.
 destruct (Nat.even u4),(Nat.even s);cbn;congruence.
Qed.
Theorem root_walk_next ws X (T1:list run) (post1:list lev) :
 lin3e664_solid.intact d0 r0 (S QL) (lin3e659_bound.wideMarker d0 r0 QL) ->
 runsZ (dP d0) post1 T1=trailRuns (lin3e594_prefix.passGaps d0 r0 (S QL) (lin3e659_bound.wideMarker d0 r0 QL)) (lin3x07_site.rearV n CR rootRow (S QL) (rowsRuns ws X)) ->
 exists Y pre T2 post2, runsZ up post1 T1=runsZ up pre Y /\
  lin3e672_lean.walks up (lin3h05_origin.atDateO true ka (S QL)) pre Y post2 T2 /\
  runsZ up post2 T2=trailRuns (lin3e594_prefix.passGaps d0 r0 (S (S QL)) (lin3x07_site.countV n CR (S (S QL)))) (lin3x07_site.rearV n CR rootRow (S (S QL)) (rowsRuns ws X)).
Proof.
 intros I1 W1. pose proof RD as (Lim & Over & First & Late).
 pose proof (conj I1 W1:lin3e716_rear.kept d0 r0 (S QL) (lin3e659_bound.wideMarker d0 r0 QL) T1 post1 _) as Kp.
 destruct (lin3h70_root.bottom_readyL true ka K) as [V Rap].
 pose proof (lin3x03_site.root_keepU n CR K Lim Over First (S QL-CR)) as Ck.
 replace (CR+(S QL-CR)) with (S QL) in Ck by (clear - Late;lia).
 change (lin3e716_iter.savedCount d0 r0 CR mR (S QL-CR)) with (lin3x07_site.countV n CR (S QL)) in Ck.
 rewrite (lin3x07_site.next_countV n CR Late) in Ck.
 destruct Ck as (M & J & F & D & P).
 destruct (lin3e716_turn.turn_kept _ _ _ _ _ _ _ V Rap (lin3e695_base.root_lined ka K) P Kp M J F D)
   as (Y & pre & T2 & post2 & Eq & Act & [_ W2]).
 rewrite late_next.
 unfold lin3x07_site.rearV in W2.
 pose proof (lin3i38_kept.rear_last d0 r0 CR mR (S QL) (lin3e729_slots.slotRuns (dP d0) rootRow (rowsRuns ws X)) ltac:(clear - Late;lia)) as RL.
 replace (S QL-1) with QL in RL by (clear;lia). rewrite RL in W2.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 exists Y,pre,T2,post2. split;[exact Eq|]. split;[exact Act|exact W2].
Qed.
Theorem line_stop_liftV : ka mod 4=1 -> 9<=ka -> fourLift ->
 lin3x07_site.lineStopV n CR rootRow (wid n) (S (S QL)) (lin3i39_rows.entryFront (Nat.even u4)) qeLift.
Proof.
 intros Irr K9 B (Pos & Pf & Q0 & Lm) FbN ws X c H.
 pose proof (turns_four Irr K9) as U4.
 pose proof RD as (Lim & Over & First & Late).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & _ & Room2 & Fit & _).
 pose proof (lin3x07_cross.date_gate n CR K RD) as FD.
 assert (K3:3<=ka) by (clear - K;lia).
 assert (Big:128<=up).
 { pose proof (proj1 (lin3e707_token.large_scale ka K3)) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia. }
 destruct (lin3x07_site.last_shiftV n CR rootRow K Lim Over First Late FbN ws X c H) as (T1 & post1 & mid & Run1 & I1 & W1 & Bs).
 destruct (root_walk_next ws X T1 post1 I1 W1) as (Y & pre & T2 & post2 & Eq & Act & W2).
 unfold lin3e20_zone.denZ in Bs.
 destruct (lin3x07_ftail.tail_liftO true n FbN QL (runsZ up post1 T1) Y T2 pre post2 mid FD Room2 Fit B Bs
   ltac:(unfold lin3e20_zone.denZ;rewrite Eq;reflexivity) Act) as (g & mid2 & Run2 & Pay & Cap & Tl).
 pose proof B as ((_ & _ & _ & En & NoPay) & Va & _).
 destruct (lin3x07_fser.series_liftO true n QL g FD Room2 En NoPay Va Pay) as ((Ser & _ & Sm & _) & (_ & Xa & _ & _)).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 destruct (lin3x07_ffold.fold_enteredO true n FbN hh aa (S (S dd)) g _ mid2 Ev Lc Ser Sm Xa N0 U4 Pay Cap Tl)
   as (mid3 & qe & c' & Run3 & Sz & _ & _ & _ & Et).
 assert (Eq2:qe=qeLift) by (unfold qeLift;clear - Sz;lia). rewrite Eq2 in Et. clear Sz Eq2 qe.
 rewrite W2 in Et.
 destruct Pf as [Len Tg]. change (dP d0) with up in Tg.
 destruct (lin3i47_metfront.met_entered_any (wid n FbN) (S n) (Nat.even u4) qeLift c' _ _ mid3 Big Tg Q0
   ltac:(rewrite Len;change (upperP (S (S n)+2)) with up;clear - Lm;lia)
   ltac:(right;intro E0;rewrite E0 in Len;cbn [length] in Len;clear - Len Pos;lia) Et) as (dst & Run4 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3) Run4)|].
 rewrite Len in At. exact At.
Qed.
End Four.
Theorem line_stop_liftV_FE n CR v s : level n=4*s+5 -> Nat.even s=false -> 9<=level n -> lin3x07_site.rootDatesV n CR -> fourLift n ->
 lin3x07_site.lineStopV n CR v (wid n) (S (S (lastTurnL (level n)))) lin3f27_link.FE (qeLift n).
Proof.
 intros EL Od K9 RD B. assert (K:7<=level n) by (clear - K9;lia).
 assert (Irr:level n mod 4=1) by (rewrite EL;replace (4*s+5) with (1+(s+1)*4) by (clear;lia);rewrite Nat.Div0.mod_add;reflexivity).
 pose proof (line_stop_liftV n CR v K RD Irr K9 B) as H.
 rewrite (turns_four_even n s EL K9),Od in H. exact H.
Qed.
