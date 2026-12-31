(* 4 former files, each a module of its old name. *)
From L3 Require Import c5_to_xv5_slot b2_to_s3_walk d0_to_e18_cycle e131_to_f79_base e134_to_i06_rear e221_to_e308_gate e237_to_xx0_contact
 e270_to_e615_leaf e318_to_i23_rows e37_to_e127_toti e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e556_to_i44_tape
 e623_to_w03_size e724_to_xv5_poly f80_to_xv9_deep h95_to_xx3_read exi_to_xx3_fit e9_to_e16_pi e110_to_e766_turn e107_to_e472_return
 e35_to_e702_origin e111_conv_to_int e122_to_i44_rear.
From L3 Require lin3e93_sweep lin3e707_cost lin3b1_jump.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xy0_turn.
(* A register reads what one turn of a kept row left: a block of markers and
   a train (lin3f23_read.block_unit), then the saved markers that the turn did not
   touch. A turn takes P+3 cells and one for each marker, from every front. *)
Import lin3e594_prefix lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e714_train lin3e716_rear
 lin3e716_iter lin3e725_tag lin3e93_sweep lin3e111_marg lin3b1_jump lin3f27_link lin3i03_meter lin3ya4_miss1.
Local Opaque wideMarker valueAt p4 BQ LpN.
Section Turn.
Variables (d:ldat) (r:Z).
Local Notation P := (dP d).
Hypotheses (Pl:plainRow d r) (Rp:lin3e318_three.rapid d) (Li:lin3e316_wide.wide d).
(* The turn itself, on the way up. The markers before the last one it reads
   cost at most AP each. Below the toll the train lands at a smaller size. *)
Theorem turn_walk v z T : let h:=wideMarker d r v in canKeep d r v z ->
 lin3e672_lean.walks P (lin3e570_row.rowIn d r v) [] (trailRuns (passGaps d r v z) T) []
   (trailRuns (passGaps d r (S v) h) (putRear d r v z T)).
Proof.
 intros h (Z & Fit & F & Dig & Land). pose proof (proj1 Pl) as V.
 destruct (lin3e664_prefix.usable d r v V) as (Hu & Offer). fold h in Hu,Offer.
 unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. fold h in Fit.
 assert (H:h<=z<=v) by lia.
 pose proof (lin3e669_scan.walked_at d r v h V ltac:(lia) Offer Land) as W.
 destruct (lin3e675_drop.saved_next d r v h (proj1 V) ltac:(lia)) as [E N]. unfold putRear. fold h.
 set (y:=valueAt d r v h) in *.
 assert (Turn:exists A B,lin3e675_drop.rowTurn P (lin3e570_row.rowIn d r v) (saved d r v h) A B /\
   trailRuns (passGaps d r v z) T=trailRuns (passGaps d r v h) A /\
   B=trailRuns [sixGap P] (if Z.leb (tollL P) y then runsA P (Some (Z.to_N (y-tollL P))) (remainderAt d r v z h T)
     else lin3e675_drop.leanRearG P y (lin3e657_gap.gapAt d r v h) (fall d y) None None (remainderAt d r v z (S h) T))).
 { destruct (Z.leb_spec (tollL P) y) as [Cost|Cost].
   - do 2 eexists. split;[exact (lin3e675_drop.toll_turn P _ _ _ ltac:(pose proof (proj1 (proj1 (proj2 V)));lia) W ltac:(rewrite E;exact (conj (proj1 (proj2 (lin3e38_lvk.costs_R P (proj1 (proj2 V))))) Cost)))|].
     split;[exact (cut_row d r v z h T (proj1 H))|]. rewrite E. reflexivity.
   - pose proof (lin3e695_drop.aligned_drop d _ Li Dig (conj F Cost)) as Dr.
     pose proof (lin3f56_lean.old_value d r v h V Rp ltac:(lia)) as Old. fold y in Old.
     destruct (lin3e717_lean.lean_cost _ _ _ (proj1 (proj2 V)) (conj F Cost) Old) as (Pos & _ & G & _).
     fold h y in G. pose proof (p4_nonneg P).
     do 2 eexists. split;[apply (lin3e675_drop.lean_turn P _ _ (fall d y) (lin3e657_gap.gapAt d r v h) None None (remainderAt d r v z (S h) T) W);
       rewrite E;[lia|exact Dr|unfold lin3e675_drop.lean_room,lin3e657_gap.gapAt;rewrite Z2N.id by exact Pos;lia]|].
     split;[|rewrite E;reflexivity].
     rewrite (cut_row d r v z (S h) T ltac:(lia)),lin3e672_return.pass_more. apply lin3e323_base.split_trail. }
 destruct Turn as (A & B & Go & -> & ->). unfold lin3e675_drop.rowTurn in Go. rewrite N in Go. exact Go.
Qed.
Variable x:nat.
Hypotheses (X:x<=1) (Big:128<=P).
(* A block, its train of any size and the untouched markers hs behind it. *)
Lemma object_read fr gs K g hs w s : let n:=length gs+K in gs<>[] ->
 Forall (fun a=>(BQ (limit P)<=Z.of_N a<=64*p4 P)%Z) gs -> (forall c,lin3e714_step.endRes c gs=2) -> 1<=K<=P ->
 lin3e717_paid.endBounds P (limit P) g -> Forall (ranged P) hs -> w+n+3+length hs<=limit P -> standsAt x P fr w s ->
 exists o l e f,StepM s o l e /\ settled f=FE /\ standsAt x P f (w+n+2+length hs) e /\
  forall T,den (trailRuns gs (runsA K (Some g) (trailRuns hs T))) 0inf=o (den T 0inf).
Proof.
 cbv zeta. intros N F Last Kb (G & Rg) Hs Lim H.
 destruct (lin3f23_read.block_unit fr x P P (BQ (limit P)) w gs K g s X Big Big ltac:(lia) N F Last
   (lin3e123_tg.BQ_up (lag (settled fr) x+w+(length gs+K)) (limit P) _ (Z.le_refl _) ltac:(destruct fr;cbn [settled lag];lia)) G (fun _ _ _ A=>A) H) as (a & Run1 & M). rewrite Rg in M.
 destruct (enter_markers _ x P hs (w+(length gs+K)+2) a X Big Hs ltac:(lia) (ex_intro _ 3 (conj (fun _=>eq_refl) M))) as (o2 & l2 & e & f & Run2 & Same & End & D2).
 do 2 eexists. exists e,f. split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[rewrite Same;destruct fr;reflexivity|]. split;[exact End|]. intro T. rewrite lin3e718_object.view_unit,<-D2. reflexivity.
Qed.
Theorem turn_read fr v z w s : let h:=wideMarker d r v in
 3<=v -> lin3f56_lean.clearOK d r v -> feeBound d r v -> canKeep d r v z -> pricesFit d r v z ->
 w+P+5+(z-h)<=limit P -> standsAt x P fr w s ->
 exists o l e f,StepM s o l e /\ settled f=FE /\ standsAt x P f (w+(P+3)+(z-h)) e /\
  forall T,den (putRear d r v z T) 0inf=o (den T 0inf).
Proof.
 intros h V Cl Fee (_ & Fit & F & Dig & _) G Lim H. unfold putRear,remainderAt. unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. fold h in Fit|-*.
 set (y:=valueAt d r v h) in *.
 assert (Rest:forall j,length (skipn j (passGaps d r v z))=z-j /\ Forall (ranged P) (skipn j (passGaps d r v z))).
 { intro j. destruct G as [Len G]. rewrite length_skipn,Len. split;[reflexivity|].
   rewrite <-(firstn_skipn j _) in G. apply Forall_app in G. exact (Forall_impl _ (fun a A=>proj1 A) (proj2 G)). }
 pose proof (lin3e707_cost.small_cost P _ Big (le_n _):(BQ (limit P)<=p4 P)%Z) as Low.
 pose proof (lin3e35_hcr.pow4_L P) as Six. rewrite <-p4_eq,lin3e93_sweep.fourS in Six.
 destruct (Z.leb_spec (tollL P) y) as [Cost|Cost].
 - assert (Unit:(BQ (limit P)<=Z.of_N (sixGap P)<=64*p4 P)%Z) by (rewrite lin3xe3_bottom.six_val;lia).
   destruct (Rest h) as [Len T]. pose proof (lin3f56_lean.paid_gap d r v _ (le_n _) Pl Rp V Cl Fee Cost) as E.
   destruct (object_read fr [sixGap P] P _ _ w s ltac:(discriminate)
     (Forall_cons _ Unit (Forall_nil _)) (fun _=>lin3e111_int.six_res P) ltac:(lia) E T
     ltac:(rewrite Len;cbn [length];lia) H) as (o & l & e & f & Run & Same & M & D).
   exists o,l,e,f. split;[exact Run|]. split;[exact Same|]. split;[|exact D]. rewrite Len in M. cbn [length] in M.
   replace (w+(P+3)+(z-h)) with (w+(1+P)+2+(z-h)) by lia. exact M.
 - assert (J:h<z) by lia. destruct (Rest (S h)) as [Len T].
   assert (Dr:lin3e675_drop.dropAt P y (fall d y)) by exact (lin3e695_drop.aligned_drop d _ Li Dig (conj F Cost)).
   destruct (lin3f56_lean.lean_gap d r v _ (le_n _) Pl Rp V (conj F Cost)) as [Mid E].
   destruct (lin3f56_lean.drop_pays d r v _ (le_n _) _ Cl Cost Dr) as [Kp Tp]. fold h y in Mid,E,Tp.
   set (K:=fall d y) in *. assert (Kb:1<=K<P) by (pose proof (proj1 Dr);lia).
   destruct (lin3xt2_read.tail_shape P K y Kb) as (Ln & Lr).
   destruct (object_read fr (sixGap P::lin3xt2_read.tailGs P K y) K _ _ w s ltac:(discriminate)
     (lin3xt2_read.tail_fit P K y Kb _ (p4 P) ltac:(rewrite N2Z.inj_mul in Kp;exact Kp) (conj Tp Mid) (Z.le_refl _)) (fun c=>Lr _) ltac:(lia) E T
     ltac:(rewrite Len;cbn [length];rewrite Ln;lia) H) as (o & l & e & f & Run & Same & M & D).
   exists o,l,e,f. split;[exact Run|]. split;[exact Same|]. split;[|exact D]. rewrite Len in M. cbn [length] in M. rewrite Ln in M.
   replace (w+(P+3)+(z-h)) with (w+(S (P-K+1)+K)+2+(z-S h)) by lia. exact M.
Qed.
End Turn.
End lin3xy0_turn.

Module lin3xy0_link.
(* A row stores its slot at the cut u or at u+1, then runs one turn
   per date until its deadline. The same description covers both heads. *)
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound lin3e716_iter lin3e766_roll lin3e725_tag lin3f80_f55_rows lin3ya4_miss1.
Local Notation limit := lin3e714_train.limit.
Local Opaque wideMarker.
(* Only a slot at the deadline itself is reached from the side of F1. *)
Definition next (short:bool) (F:lin3f27_link.front->lin3f27_link.front) fr := F (if short then lin3f27_link.settled fr else lin3f27_link.FE).
(* A register crosses a row with the rear B. The lower bounds on its width
   count P+3 cells for every turn of a row, and a slot repays the turn that
   made it. *)
Definition crossRow P c advance bound fr fo B : Prop :=
 forall w s,Pnx P+P/8+1<=w+advance*(P+3) ->
 w+bound+4<=limit P -> lin3f27_link.standsAt (head c) P fr w s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\
   lin3f27_link.standsAt (head c) (Pnx P) fo y e /\
   w<=y<=w+bound /\
   forall T,den (B T) 0inf=o (den T 0inf).

Definition atDate d r u a slot t (T:list lin3b2_rle.run) := afterPasses d r a (u/2) t (slot T).
Definition stepAt d r u a S0 t := forall T,
 lin3e672_lean.walks (dP d) (lin3e570_row.rowIn d r t) [] (atDate d r u a S0 t T) []
   (atDate d r u a S0 (S t) T).

Section Read.
Variables (d:ldat) (r:Z) (u m:nat).
Local Notation h := (u/2).
Local Notation P := (dP d).
(* The growth that a slot at the date a allows: one turn more for a date more. *)
Definition slotRise a := (a-u)*(P+3)+3*P+10.
(* The whole row grows by no more than a slot at the deadline would allow
   and the h markers of the slot. *)
Definition rowRise := h+slotRise m.
Definition rowRead a c S0 F fr :=
 crossRow P c (m-S u) rowRise fr (next (a=?m) F fr) (atDate d r u a S0 m).

(* Neither the deadline nor the head occurs in this invariant. *)
Definition turns a := plainRow d r /\ lin3e318_three.rapid d /\
 lin3e316_wide.wide d /\ lin3f56_lean.clearOK d r a /\
 forall t,canKeep d r (a+t) (savedCount d r a h t).
Lemma latest a M : a<M -> savedCount d r a h (M-a)=wideMarker d r (M-1).
Proof.
 intro L. replace (M-a) with (S (M-a-1)) by lia. cbn [savedCount]. f_equal. lia.
Qed.

(* What a row keeps when its slot S0 is in place at the date a: its saved
   markers, all later turns and the reading of the slot by either head.
   The slot repays the turn spent on it. Deadline, stop and reader are chosen later. *)
Definition slotLaw a S0 F := u<=a<=S u /\ pricesFit d r a h /\ turns a /\
 bothRead ((a-u)*(P+3)) (slotRise a) (slotRise a+2) P S0 F.
Lemma head_digit c : head c<=1. Proof. destruct c;repeat constructor. Qed.
(* The price at the marker 0 grows from turn to turn, so the last turn bounds
   every fee. *)
Lemma fees v n : plainRow d r -> lin3e318_three.rapid d -> lin3f27_link.feeBound d r (v+n) -> lin3f27_link.feeBound d r v.
Proof.
 intros Pl Rp. induction n as [|n IH];intro F;[rewrite Nat.add_0_r in F;exact F|]. apply IH.
 pose proof (lin3f56_lean.old_value d r (v+S n) 0 (proj1 Pl) Rp ltac:(lia)) as O.
 replace (v+S n-1) with (v+n) in O by lia. unfold lin3f27_link.feeBound in *. lia.
Qed.
(* The turns from the date a on, read from the last one back. *)
Lemma rewind a x t : turns a -> pricesFit d r a h -> 3<=a -> 128<=P -> x<=1 -> (forall n,n<t -> lin3f27_link.feeBound d r (a+n)) ->
 forall fr w s,w+t*(P+3)+h+5<=limit P+savedCount d r a h t -> lin3f27_link.standsAt x P fr w s ->
 exists o l e y g,lin3f79_base.StepOKL s o l e /\ lin3f27_link.settled g=(if t=?0 then lin3f27_link.settled fr else lin3f27_link.FE) /\
  lin3f27_link.standsAt x P g y e /\ y+savedCount d r a h t=w+t*(P+3)+h /\ forall T,den (rearAfter d r a h t T) 0inf=o (den T 0inf).
Proof.
 intros (Pl & Rp & Li & Cl & Keep) Fit A Big X.
 assert (Small:forall n,savedCount d r a h n<=h).
 { induction n as [|n IH];[exact (le_n _)|]. destruct (Keep n) as (_ & [L|[L _]] & _);cbn [savedCount];lia. }
 induction t as [|t IH];intros Fee fr w s Lim H.
 { do 2 eexists. exists s,w,fr. split;[exact (lin3f79_base.StepOKL_id s)|]. split;[reflexivity|]. split;[exact H|].
   split;[cbn [Nat.mul savedCount];lia|reflexivity]. }
 pose proof (Small t) as Z. change (savedCount d r a h (S t)) with (wideMarker d r (a+t)) in *.
 assert (Tags:pricesFit d r (a+t) (savedCount d r a h t)).
 { destruct t as [|t];cbn [savedCount];[rewrite Nat.add_0_r;exact Fit|]. rewrite Nat.add_succ_r. exact (emitted_tags d r (a+t) Pl). }
 pose proof (Keep t) as Now. assert (Le:wideMarker d r (a+t)<=savedCount d r a h t) by (destruct Now as (_ & [L|[L _]] & _);lia).
 destruct (lin3xy0_turn.turn_read d r Pl Rp Li x X Big fr (a+t) (savedCount d r a h t) w s ltac:(lia)
   (fun v y V=>Cl v y ltac:(lia)) (Fee t (le_n _)) Now Tags ltac:(lia) H) as (o1 & l1 & e1 & g1 & Run1 & S1 & M1 & D1).
 destruct (IH (fun n N=>Fee n (Nat.lt_lt_succ_r _ _ N)) g1 (w+(P+3)+(savedCount d r a h t-wideMarker d r (a+t))) e1 ltac:(lia) M1) as (o2 & l2 & e & y & g & Run2 & S2 & M2 & Y & D2).
 do 2 eexists. exists e,y,g. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[rewrite S2,S1;destruct t;reflexivity|]. split;[exact M2|]. split;[lia|].
 intro T. cbn [rearAfter]. rewrite D1,D2. reflexivity.
Qed.
(* A register that enters a row crosses its saved markers of the date M,
   all later turns and the slot. It comes from the row below, or from the free row. *)
Theorem read_row a S0 F M c fr w s :
 slotLaw a S0 F -> 9<=u -> a<M -> 128<=P -> lin3f27_link.feeBound d r (M-1) ->
 Pnx P+P/8+1<=w+(M-S u)*(P+3) ->
 w+(M-u)*(P+3)+h+3*P+14<=limit P -> lin3f27_link.standsAt (head c) P fr w s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ lin3f27_link.standsAt (head c) (Pnx P) (F lin3f27_link.FE) y e /\
  w+(M-u)*(P+3)+h<=y<=w+(M-u)*(P+3)+h+3*P+10 /\
  forall T,den (atDate d r u a S0 M T) 0inf=o (den T 0inf).
Proof.
 intros (Aa & Fit & Law & Rd) X L Big Fee Lo Hi At. pose proof Law as (Pl & Rp & _).
 destruct (emitted_tags d r (M-1) Pl) as (Len & Tags). replace (S (M-1)) with M in Len,Tags by lia.
 pose proof (lin3v06_grow.wide_le d r (M-1)) as Half. pose proof (Nat.Div0.mul_div_le (M-1) 2) as H2.
 pose proof (Nat.div_mod_eq u 2) as H3. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as H4.
 pose proof (Nat.mul_le_mono_l 1 (P+3) (M-u) ltac:(lia)) as H5.
 pose proof (latest a M L) as E. set (t:=wideMarker d r (M-1)) in *.
 assert (Cost:(M-u)*(P+3)=(M-a)*(P+3)+(a-u)*(P+3)) by (rewrite <-Nat.mul_add_distr_r;f_equal;clear - Aa L;lia).
 pose proof (Nat.mul_le_mono_r (M-S u) (M-a) (P+3) ltac:(clear - Aa;lia)) as Low.
 destruct (enter_markers fr (head c) P (lin3e594_prefix.passGaps d r M t) w s (head_digit c) Big (lin3f16_older.tagged_ranged _ _ Tags)
   ltac:(rewrite Len;clear - Hi H2 H3 H4 H5 Half L Aa;lia) At) as (o0 & l0 & e0 & g0 & Run & _ & In & D0). rewrite Len in In.
 destruct (rewind a (head c) (M-a) Law Fit ltac:(clear - X Aa;lia) Big (head_digit c)
   (fun n N=>fees (a+n) (M-1-(a+n)) Pl Rp ltac:(replace (a+n+(M-1-(a+n))) with (M-1) by lia;exact Fee)) g0 (w+t) e0
   ltac:(rewrite E;pose proof (Nat.le_0_l ((a-u)*(P+3)));clear - Cost Hi H;lia) In) as (o1 & l1 & e1 & y1 & g1 & Run1 & Same & End & Y & D1).
 rewrite E in Y. rewrite (proj2 (Nat.eqb_neq (M-a) 0) ltac:(clear - L;lia)) in Same.
 pose proof (Rd g1 (head c) (head_digit c)) as Er. unfold slotRise in Er. rewrite Same in Er.
 destruct (Er y1 e1 ltac:(clear - Y Lo Low H2 H3 H4 Aa Half;lia) ltac:(clear - Y Hi Cost;lia) End) as (o2 & l2 & e2 & y & Run2 & At2 & Y2 & D2).
 do 2 eexists. exists e2,y.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2))|].
 split;[exact At2|]. split;[clear - Y Y2 Cost;lia|].
 intro T. unfold atDate,afterPasses. rewrite E,D0,D1,D2. reflexivity.
Qed.
Lemma slot_turns a S0 F t : slotLaw a S0 F -> a<=t -> stepAt d r u a S0 t.
Proof.
 intros (_ & _ & (Pl & Rp & Li & _ & Keep) & _) J T. specialize (Keep (t-a)). replace (a+(t-a)) with t in Keep by lia.
 pose proof (lin3xy0_turn.turn_walk d r Pl Rp Li t _ (rearAfter d r a h (t-a) (S0 T)) Keep) as Go.
 unfold atDate,afterPasses. replace (S t-a) with (S (t-a)) by lia. cbn [savedCount rearAfter]. replace (a+(t-a)) with t by lia. exact Go.
Qed.
Theorem read_slot a S0 F :
 9<=u -> 128<=P -> a<=m -> slotLaw a S0 F -> lin3f27_link.feeBound d r (m-1) ->
 forall c fr,rowRead a c S0 F fr.
Proof.
 intros X Big Am Law Last. pose proof (proj1 Law) as Aa. intros c fr w s Lo Hi H.
 unfold rowRise in *. pose proof (Nat.le_0_l ((m-a)*(P+3))). pose proof (Nat.le_0_l ((a-u)*(P+3))).
 assert (Cost:(m-u)*(P+3)=(m-a)*(P+3)+(a-u)*(P+3)) by (rewrite <-Nat.mul_add_distr_r;f_equal;lia).
 destruct (Nat.eq_dec a m) as [Eq|Lt].
 - rewrite <-Eq in *. destruct Law as (_ & Fit & _ & Rd).
   apply (both_markers _ _ (slotRise a+2) _ _ _ _ Big (lin3f16_older.tagged_ranged _ _ (proj2 Fit)) ltac:(lia)) in Rd. rewrite (proj1 Fit) in Rd.
   destruct (Rd fr _ (head_digit c) w s ltac:(replace (a-S u) with 0 in Lo by lia;lia) ltac:(lia) H) as (o & l & e & y & Run & At & Y & Out).
   exists o,l,e,y. split;[exact Run|]. split.
   + unfold next. rewrite Nat.eqb_refl. exact At.
   + split;[lia|]. intro T. unfold atDate,afterPasses. rewrite Nat.sub_diag. exact (Out T).
 - unfold slotRise in *.
   destruct (read_row a S0 F m c fr w s Law X ltac:(lia) Big Last Lo ltac:(lia) H) as (o & l & e & y & Run & At & Y & D).
   exists o,l,e,y. split;[exact Run|]. split.
   + unfold next. rewrite (proj2 (Nat.eqb_neq a m) Lt). exact At.
   + split;[lia|exact D].
Qed.
End Read.
End lin3xy0_link.

Module lin3xt0_krow.
(* The original slot. A paid turn supplies both the forward pass
   and the saved-marker invariant used by the reader. *)
Import lin3e41_tow lin3e570_row lin3e729_caller lin3e729_slots lin3ya4_miss1.
Local Opaque rowPrice returnFields lin3e227_upper.tollL.
Theorem returned_law d r u : let P:=dP d in let v:=returnFields d r u in
 lin3e725_tag.plainRow d r -> 128<=P -> (rowPrice d r (u-1)<=lin3e9_unit.AP P)%Z -> slotSeen P v -> 1<=u ->
 lin3e729_row.readyRow d r u -> lin3f56_lean.clearOK d r u -> (lin3e227_upper.tollL P<=rowPrice d r u)%Z ->
 lin3xy0_link.slotLaw d r u u (slotRuns P v) (fun fr=>afterSlot fr v).
Proof.
 intros P v Pl Big Cap Seen U Rd Cl Tl.
 pose proof (lin3e735_train.original_prices d r u Pl U Cap) as Fit. pose proof Rd as (_ & Rp & Li & _).
 split;[lia|]. split;[exact Fit|]. split.
 { exact (conj Pl (conj Rp (conj Li (conj Cl (lin3e771_retry.paid_keep d r u (proj1 Pl) Rd Tl))))). }
 unfold lin3xy0_link.slotRise. rewrite Nat.sub_diag,Nat.mul_0_l.
 refine (both_more _ _ _ _ _ _ _ _ _ (slot_both P v Big Seen) _ _ _);[|lia|lia].
 destruct v as [[G [a|]] [b|]];cbn [slotLow];lia.
Qed.
End lin3xt0_krow.

Module lin3xv4_state.
(* A single composition law for ordinary rows and the line. *)
Import lin3e20_zone lin3f27_fold lin3xv4_link.
(* Compose the reader of the first row with the remaining stack.
   The upper bound adds. The lower bound of the first row survives. *)
Lemma stack_cons P c n g h advance f mid out B C :
 128<=P -> lin3xy0_link.crossRow P c advance g f mid B ->
 stackRead (Pnx P) c n h mid out C ->
 stackRead P c (S n) (g+h) f out (fun T=>B (C T)).
Proof.
 intros Big Row Tail w s Lo Hi At. cbn [liftP] in Lo|-*.
 pose proof (lin3i49_form.lift_le n (Pnx P)) as LL.
 pose proof (Nat.Div0.div_le_mono P (liftP n (Pnx P)) 8 ltac:(unfold Pnx in LL|-*;lia)) as Le.
 pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as LM.
 destruct (Row w s ltac:(apply Nat.le_trans with w;[lia|apply Nat.le_add_r]) ltac:(lia) At)
   as (o & l & e & y & R & E & W & D).
 destruct (Tail y e ltac:(lia) ltac:(lia) E)
   as (o' & l' & e' & y' & R' & E' & W' & D').
 do 3 eexists. exists y'. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ R R')|].
 split;[exact E'|]. split;[clear - W W';lia|]. intro T. rewrite D,D'. reflexivity.
Qed.
Lemma stack_empty P c f : stackRead P c 0 0 f f (fun T=>T).
Proof.
 intros w s _ _ At. do 2 eexists. exists s,w.
 split;[exact (lin3f79_train.train_nil s)|].
 split;[exact At|]. split;[lia|reflexivity].
Qed.
End lin3xv4_state.
