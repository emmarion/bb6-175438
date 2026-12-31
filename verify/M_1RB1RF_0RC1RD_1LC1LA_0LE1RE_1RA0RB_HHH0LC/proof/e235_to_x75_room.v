(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand e112_to_e216_room e136_to_e608_balance e17_to_e54_endl e197_to_e356_size
 e206_to_e618_low e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e22_to_e57_ev e237_to_xx0_contact e242_to_f44_endv
 e270_to_e615_leaf e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e39_to_w48_pow e488_to_e607_rise e494_to_h10_route e53_to_e231_rear
 e558_to_e583_call e77_to_e98_inst e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept e89_to_e701_range e111_conv_to_int e134_to_i06_rear.
From L3 Require lin3e134_tok lin3e221_loop lin3e233_train lin3e35_kap lin3e476_step lin3e93_sweep lin3r_rules lin3h94_tail lin3e105_skel.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e614_run.
Import lin3e224_margin lin3e221_next lin3h05_origin.
Local Open Scope nat_scope.
Lemma earlier_roomO o m Q J : Q<=J -> roomAtO o m J -> roomAtO o m Q.
Proof. unfold roomAtO,margin,smallIndex,indexO,countO. lia. Qed.
End lin3e614_run.

Module lin3e636_ports.
Import lin3b2_rle lin3r_rules lin3e20_zone lin3e577_tick lin3e529_install lin3e526_join lin3e583_pass.
Local Open Scope nat_scope.
Definition site := nat -> list lev -> Q*tape -> Prop.
Definition visitState := list run -> site.
(* The first m visits that stay in the rows. *)
Definition flatVisits P (f:nat->Z) m (B:visitState) := forall R j t c v,
 j<m -> B R j t c -> goesUp P (f j) t v -> exists dst,c -[tm]->+ dst /\ B R (S j) v dst.
(* Every visit beyond the rows is one request: a stop of the register, a band
   for the amount that comes back, and a class of words left behind the rows. *)
Record deal := Deal { stop:side->side->Q*tape->Prop; price:nat->Prop; rear:list run->Prop }.
(* The machine can answer at the word R, whatever stands to the left. *)
Definition answers D R := forall l c,stop D l (den R 0inf) c ->
 exists T v dst,(price D v /\ rear D T) /\ c -[tm]->* dst /\ exitForm l v (den T 0inf) dst.
(* The rows can make the request and take the amount. *)
Definition issue P (f:nat->Z) D (X:site) (B:visitState) j z :=
 forall next c,exits P (f j) z (stop D) next -> X j z c ->
 exists T v dst,(price D v /\ rear D T) /\ c -[tm]->+ dst /\ B T (S j) (next v) dst.
Definition serves P f m (B:visitState) := flatVisits P f m B /\
 forall R D,answers D R -> forall j z,j<m -> issue P f D (B R) B j z.
Lemma run_climb {P f m B R} (Flat:flatVisits P f m B) {i q z w c} :
 climbs P f i q z w -> B R i z c -> i+q<=m -> exists dst,c -[tm]->* dst /\ B R (i+q) w dst.
Proof.
 revert i z c. induction q as [|q IH];intros i z c T Start Bound.
 - destruct T. rewrite Nat.add_0_r. exists c. exact (conj (evstep_refl _ _) Start).
 - destruct T as (t & One & More).
   destruct (Flat R i z c t ltac:(lia) Start One) as (mid & Move & Next).
   replace (i+S q) with (S i+q) in Bound |- * by lia.
   destruct (IH _ _ _ More Next Bound) as (dst & Rest & Done).
   exists dst. exact (conj (evstep_trans _ _ _ _ (progress_evstep _ _ _ Move) Rest) Done).
Qed.
End lin3e636_ports.

Module lin3h13_start.
Import lin3r_rules lin3b2_rle lin3e25_body lin3e93_sweep lin3e203_ret lin3e233_mark lin3e366_train lin3e306_contact lin3e371_end lin3e521_scale
 lin3e526_join lin3e532_budget lin3e529_install lin3e636_ports lin3e233_train lin3e20_zone.
Import lin3e602_drive.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt p4.
(* What a contact does: it pays between 4^(e-2) and 80*4^e, spends at most 4^(e+3)
   of the gap g, and leaves the rear W. *)
Definition pricedAt e v := (p4 (e-2)<=Z.of_nat (v+2)<=80*p4 e)%Z.
Definition pays (W:nat->side) e g l c :=
 exists v f dst,pricedAt e v /\ (Z.of_nat g-power e<=Z.of_nat f<=Z.of_nat g)%Z /\ Fin (W f) /\
 c -[tm]->* dst /\ exitForm l v (W f) dst.
(* The two contacts of a kind of level: a turn at the last row, and the contact
   with a loose row. They see the register and the rear, not the rows. *)
Definition contacts (Rear:bool->nat->nat->side) :=
 (forall q p g l c,let e:=sizeD q (p-2) in scales3 q (p-2) -> (2*power e<=Z.of_nat g)%Z ->
   turnStop q l (Rear true p g) c -> pays (Rear false e) e g l c) /\
 (forall C h g l c,let e:=dbHeight C h in spacing C h -> (2*power e<=Z.of_nat g)%Z ->
   looseStop (PEof C) l (Rear false h g) c -> pays (Rear true e) e g l c).
(* So both are requests, for as long as the credit of the gap lasts. *)
Definition turns (Kept:bool->nat->list run->Prop) E :=
 (forall q p R,let e:=sizeD q (p-2) in scales3 q (p-2) -> e<=E -> Kept true p R ->
   answers (Deal (turnStop q) (pricedAt e) (Kept false e)) R) /\
 (forall C h R,let e:=dbHeight C h in spacing C h -> e<=E -> Kept false h R ->
   answers (Deal (looseStop (PEof C)) (pricedAt e) (Kept true e)) R).
Theorem rear_turns Rear i top E : contacts Rear -> E+3<=i -> turns (kept i top Rear) E.
Proof.
 intros [Turn Touch] Cap.
 assert (Go:forall a b h e R l c,h<e -> e<=E -> kept i top Rear a h R ->
   (forall g,Rear a h g=den R 0inf -> (2*power e<=Z.of_nat g)%Z -> pays (Rear b e) e g l c) ->
   exists T v dst,(pricedAt e v /\ kept i top Rear b e T) /\ c -[tm]->* dst /\ exitForm l v (den T 0inf) dst).
 { intros a b h e R l c Up Le (g & Top & Money & Eq) Pay. destruct (spend i h e g Up ltac:(lia) Money) as [Funds Next].
   destruct (Pay g Eq Funds) as (v & f & dst & Fee & Gap & (T & Store) & Run & Out). exists T,v,dst. rewrite <-Store.
   split;[|exact (conj Run Out)]. split;[exact Fee|]. exists f. split;[lia|]. exact (conj (Next f (proj1 Gap)) Store). }
 split.
 - intros q p R e Scale Le Held l c Hold. apply (Go true false p e R l c ltac:(unfold e,sizeD,z3;lia) Le Held).
   intros g Eq Funds. cbn [stop] in Hold. rewrite <-Eq in Hold. exact (Turn _ _ _ _ _ Scale Funds Hold).
 - intros C h R e Size Le Held l c Hold. apply (Go false true h e R l c ltac:(unfold e,dbHeight,endHeight;lia) Le Held).
   intros g Eq Funds. cbn [stop] in Hold. rewrite <-Eq in Hold. exact (Touch _ _ _ _ _ Size Funds Hold).
Qed.
(* The first register of a level stands at the root. The word behind it and the height i come from the start. *)
Definition registerAt o n e i top Rear c := exists v R,pricedAt e v /\ kept i top Rear true e R /\
 lin3h05_origin.freeAtO o (S n) R 1 (lin3e227_start.zStart (lin3e221_loop.level n) (v+2)) c.
End lin3h13_start.

Module lin3h13_trains.
Import lin3d25_train lin3h13_start lin3e602_drive.
Import lin3e366_ends lin3e20_zone lin3e25_body lin3e93_sweep lin3e203_ret lin3e371_end lin3e610_shift.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma train_contacts r : Fin r -> contacts (trainRear r).
Proof.
 intro Fr. split.
 - intros q p g l c e Scale Funds (I & B & Mid & Mass & Hold).
   assert (Ep:p=S (S (p-2))) by (destruct Scale;lia). rewrite Ep in Hold.
   destruct (turn_death q (p-2) I B l g r c Scale Mid Mass ltac:(fold e;pose proof (Z.pow_nonneg 4 (Z.of_nat (e+3)) ltac:(lia));unfold power in *;lia) Hold)
     as (y & f & ((Lo & Hi) & Left) & Run). fold e in Lo,Hi,Left.
   pose proof (token_height _ y Lo) as Two.
   pose proof (lin3e216_room.compare_p4 (e-2) (S e) ltac:(lia)) as Lower. pose proof (four_pos e).
   exists (y-2),f. eexists. replace (y-2+2) with y by lia.
   split;[unfold pricedAt;lia|]. split;[exact Left|].
   split;[exact (Fin_train _ _ _ _ Fr)|]. split;[exact Run|].
   left. eexists. split;[symmetry;exact (open_train _ _ _ _ (Nat.lt_0_succ _))|]. replace (y-2+2) with y by lia. reflexivity.
 - intros C h g l c e [L U] Funds (D & B & (Band & Mass) & Ready).
   destruct (loose_death (PEof C) h D B l g r c ltac:(lia) ltac:(clear - U;lia) Band Mass ltac:(change (power e<=Z.of_nat g)%Z;pose proof (Z.pow_nonneg 4 (Z.of_nat (e+3)) ltac:(lia));unfold power in *;lia) Ready)
     as (y & f & ((Big & Hi) & Left) & Run). change (endHeight (PEof C) h) with e in Big,Hi,Left.
   pose proof (token_height _ y Big) as Two. rewrite fourS in Big. pose proof (four_pos e). pose proof (lin3e216_room.compare_p4 (e-2) e ltac:(lia)) as Lower.
   exists (y-2),f. eexists. replace (y-2+2) with y by lia.
   split;[unfold pricedAt;lia|]. split;[exact Left|].
   split;[exact (Fin_train _ _ _ _ Fr)|]. split;[exact Run|].
   left. eexists. split;[symmetry;exact (open_train _ _ _ _ (Nat.lt_0_succ _))|]. replace (y-2+2) with y by lia. reflexivity.
Qed.
End lin3h13_trains.

Module lin3h13_words.
Import lin3e366_ends lin3h80_wake lin3h80_last lin3e131_frzt1 lin3e521_scale lin3h13_start lin3h09_side.
Import lin3e20_zone lin3e25_body lin3e93_sweep lin3e203_ret lin3e233_train lin3e366_train.
Local Open Scope nat_scope.
Lemma power_unit e : power e=(64*p4 e)%Z.
Proof. unfold power. rewrite <-p4_eq,lin3e93_sweep.p4plus. change (p4 3) with 64%Z. lia. Qed.
Local Opaque p4.
(* Both contacts of a level with the words are crossings of a suffix, with the gap g and the word r behind it. *)
Lemma word_contacts r : Fin r -> contacts (wordRear r).
Proof.
 intro Fr. split.
 - intros q p g l c e Scale Funds (I & B & Mid & Mass & Hold). rewrite power_unit in Funds. pose proof (four_pos e) as Pos. destruct Scale as (P & Q & Q3).
   replace p with (S (S (p-2))) in Hold by lia. set (p0:=p-2) in *. pose proof (four_pos q). pose proof (four_pos p0).
   destruct (cross_dead 5 (S p0) K1 K1 p0 1 q _ _ KE 0 e _ ltac:(lia) ltac:(lia) (cross_cost p0 q ltac:(lia) ltac:(lia)) ltac:(discriminate) (middle_margin q p0 I Q Mid)
     ltac:(replace e with (3+(q+S (S p0))) by (unfold e,sizeD,z3;lia);reflexivity)) as (len & st & Step & Good & _ & La & Len).
   destruct (cross_gap 5 K1 p0 q _ len KE e _ _ st B l g r c ltac:(lia) ltac:(lia) ltac:(lia) Step Good ltac:(unfold e,sizeD,z3;lia) La ltac:(lia) ltac:(lia) Hold ltac:(lia)) as (v & f & dst & Pay & Gap & Run & Out). pose proof (p4plus 2 (e-2)) as E2. replace (2+(e-2)) with e in E2 by (unfold e,sizeD;lia). change (p4 2) with 16%Z in E2.
   exists v,f,dst. split;[unfold pricedAt;lia|]. split;[rewrite power_unit;lia|]. split;[exact (fin_word r false _ _ Fr)|]. split;[exact (progress_evstep _ _ _ Run)|].
   unfold wordRear. replace e with (S (S (e-2))) by (unfold e,sizeD;lia). rewrite lin3e77_real.WOv_fzB by lia. exact Out.
 - intros C h g l c e Size Funds (D & B & (Band & Mass) & Ready). rewrite power_unit in Funds. pose proof (four_pos e) as Pos. unfold lin3e521_scale.spacing in Size.
   unfold wordRear in Ready. replace h with (S (S (h-2))) in Ready by lia. rewrite lin3e77_real.WOv_fzB in Ready by lia. set (p0:=h-2) in *. set (q:=PEof C) in *. pose proof (four_pos p0).
   assert (Ee:5<=e /\ e=q+p0+3) by (unfold e,dbHeight,lin3e371_end.endHeight;fold q;lia). destruct Ee as (E5 & Ee).
   destruct (cross_frozen 5 (S p0) FromE KE p0 0 q _ _ K1 1 e _ ltac:(lia) ltac:(lia) (cross_cost p0 q ltac:(lia) ltac:(lia)) (Nat.le_0_l 1) (fun _ _=>I)
     (loose_margin q (S p0) D ltac:(lia) ltac:(lia) Band) ltac:(replace e with (2+(q+0+S p0)) by lia;reflexivity)) as (a & len & st & Step & Good & _ & La & Len).
   destruct (cross_gap 5 KE p0 q a len K1 e _ _ st B l g r c ltac:(lia) ltac:(lia) ltac:(lia) Step Good ltac:(lia) La ltac:(lia) Mass Ready ltac:(lia)) as (v & f & dst & Pay & Gap & Run & Out). pose proof (p4plus 2 (e-2)) as E2. replace (2+(e-2)) with e in E2 by lia. change (p4 2) with 16%Z in E2.
   exists v,f,dst. split;[unfold pricedAt;lia|]. split;[rewrite power_unit;lia|]. split;[exact (fin_word r true _ _ Fr)|]. split;[exact (progress_evstep _ _ _ Run)|].
   unfold wordRear. replace e with (S (S (e-2))) at 1 by lia. exact Out.
Qed.
End lin3h13_words.

Module lin3e626_direct.
Import lin3e366_ends lin3e292_room lin3h80_last lin3e213_contact lin3e233_word lin3e233_middle lin3e626_kind lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
(* A register of size q behind a suffix of width p. *)
Theorem direct_leaf s p q I B l c :
 separation q p -> middle q I -> (Z.of_nat B<=8*p4 q)%Z ->
 holding (firstOdd q I) B l (suffix s p) c -> crosses (p+q+1) l c.
Proof.
 intros (A1 & A2 & A3) M L Start. pose proof (four_pos q).
 exact (cross_blank 5 s p q K1 1 _ _ B l c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) eq_refl (le_n 1) (middle_margin q p I A2 M) ltac:(lia) Start).
Qed.
End lin3e626_direct.

Module lin3e636_base.
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_row lin3e570_ready lin3e570_chain lin3e583_block lin3h50_lift.
Export lin3e636_ports.
Local Open Scope nat_scope.
Definition above d r (X:site) : site :=
 fun j t c => exists z,overRow d r j z t /\ X (thirdDate j) z c.

Definition overV (A:visitState) d r : visitState := fun R=>above d r (A R).

(* The balance of the root at its opening, the date 0 of its row. *)
Definition before (o:bool) k :=
 lin3e227_relay.balanceAt k (12-3*lin3e368_origin.origin o) (1-lin3e368_origin.origin o).

Section Parent.
Variables (d:ldat) (r:Z) (m:nat).
Local Notation P := (dP d).
Local Notation f := (rowIn d r).
Local Notation C := (Pnx P).
Local Notation g := (childClock d r).
Hypotheses (Reg:RegA P) (Fund:forall i,i<=m -> routePaid d r i).
(* One visit to the upper row takes four of the lower one. Three only
   prepare. The fourth carries the token t up, and what it leaves is the
   upper row at its next date. The opening and the return both use this. *)
Lemma to_fourth B R j t c : flatVisits P f (thirdDate m) B -> j<m -> above d r (B R) j t c ->
 exists w out mid,c -[tm]->* mid /\ B R (thirdDate j+3) w mid /\ thirdDate j+3<thirdDate m /\
 lin3e558_action.carries P (f (thirdDate j+3)) w (g j) t out /\
  forall X v dst,X (S (thirdDate j+3)) (out v) dst -> above d r X (S j) v dst.
Proof.
 intros Flat J (z & Saved & Start).
 destruct (frame_parent d r j z t Reg (fun i H=>Fund i ltac:(lia)) Saved) as (w & out & Three & Pass & Next).
 destruct (run_climb Flat Three Start ltac:(unfold thirdDate;lia)) as (mid & Run & Ready).
 exists w,out,mid. split;[exact Run|]. split;[exact Ready|]. split;[unfold thirdDate;lia|]. split;[exact Pass|].
 intros X v dst End. exists (out v). split;[apply Next|].
 replace (thirdDate (S j)) with (S (thirdDate j+3)) by (unfold thirdDate;lia). exact End.
Qed.
Theorem parent_service B : serves P f (thirdDate m) B -> serves C g m (overV B d r).
Proof.
 intros [Flat Pay]. split.
 - intros R j t c v J Start Up. destruct (to_fourth B R j t c Flat J Start) as (w & out & mid & Run & Ready & Time & Pass & Next).
   destruct (Flat R _ _ _ _ Time Ready (lin3e673_carry.parent_up Pass Up)) as (dst & Move & End).
   exists dst. exact (conj (evstep_progress_trans _ _ _ _ Run Move) (Next _ _ _ End)).
 - intros R D Ans j t J next c Ask Start. destruct (to_fourth B R j t c Flat J Start) as (w & out & mid & Run & Ready & Time & Pass & Next).
   destruct (Pay R D Ans _ w Time _ _ (lin3e673_carry.carry_exit Pass Ask) Ready) as (T & v & dst & Good & Move & End).
   exists T,v,dst. exact (conj Good (conj (evstep_progress_trans _ _ _ _ Run Move) (Next _ _ _ End))).
Qed.
End Parent.
End lin3e636_base.

Module lin3i39_tail.
Import lin3e526_path lin3r_rules lin3e20_zone lin3e672_lean lin3h05_origin lin3h07_shift lin3e223_cycle lin3e223_place lin3e224_rear.
Local Open Scope nat_scope.
Local Opaque upperP freeAtO.
Definition beforeShiftO (o:bool) m Q (out:side) c :=
 let ka:=S m+2 in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 fullGates ka b u /\
 exists s x,carryData ka b u s x /\ c=lin3e13_turn.ready (freeLeftO o m Q) ([S0]^^(N.to_nat (bigToken s x-2)) *> out).
(* A turn of the root is a walk up to the shift and then the shift. *)
Theorem shift_first o m R Q z c T post :
 let k:=S m+2 in
 first_dateO o k<=Q ->
 freeAtO o m R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ beforeShiftO o m Q (denZ (upperP k) post T) dst.
Proof.
 intros k L H W.
 pose proof (next_gates o m R Q z c L H) as Next.
 destruct (lin3e525_relay.walk_out _ _ _ _ _ _ _ _ H W) as (s & x & C & Run).
 eexists. split;[exact Run|]. split;[exact Next|].
 exists s,x. exact (conj C eq_refl).
Qed.
Theorem shift_on o m Q z T c :
 budgetO o m Q -> beforeShiftO o m Q (denZ (upperP (S m+2)) z T) c ->
 exists dst,c -[tm]->+ dst /\ freeAtO o m T (S Q) z dst.
Proof.
 intros Budget (Full & s & x & C & ->).
 assert (Paid:gates (S m+2) (indexO o Q+8) (S (S (countO o Q)))).
 { apply (lin3e308_test.next_paid (S m+2) _ _ ltac:(lia) Full).
   pose proof (proj1 (proj2 Budget)) as E. rewrite <-Nat.add_assoc.
   replace (S (S (S (S (countO o Q))))) with (countO o Q+2*2) by lia. exact E. }
 exact (shift_budgetO o m Q s x T z (or_intror (conj Budget Paid)) C).
Qed.
End lin3i39_tail.

Module lin3e673_free.
Import lin3r_rules lin3e223_place lin3e525_relay lin3e610_shift lin3e672_lean lin3h05_origin.
Local Open Scope nat_scope.
Local Opaque upperP freeAtO.
Theorem free_walkO o m R Q z c T post :
 let k:=S m+2 in
 roomAtO o m Q -> freeAtO o m R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o m T (S Q) post dst.
Proof.
 intros k Room H W. destruct (walk_out o m R Q z c T post H W) as (s & x & C & Run).
 destruct (shift_roomO o m Q s x T post Room C) as (dst & Move & F). exists dst. exact (conj (progress_trans _ _ _ _ Run Move) F).
Qed.
End lin3e673_free.

Module lin3e626_cross.
Import lin3h13_words lin3d28_dd lin3e366_ends lin3h80_wake lin3h80_last lin3e247_paid lin3e105_skel lin3d25_train lin3e51_wake lin3e203_ret
 lin3e213_contact lin3e216_room lin3e221_loop lin3e476_step lin3e233_mark lin3e366_train lin3e401_scale lin3e233_train lin3e626_kind lin3e621_exit
 lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque level.
(* The register crosses the train before the far word and then that word. *)
Theorem cross_leaf j v q p b I B l src :
 let e:=sizeD q (p-2) in
 22<=v -> far_scale e v -> (power p<=Z.of_nat b<=p4 (z3 q (p-2)))%Z -> scales3 q (p-2) ->
 lin3e233_middle.middle q I -> (Z.of_nat B<=8*p4 q)%Z ->
 holding (lin3e233_word.firstOdd q I) B l (train Short p b (right_at j v)) src ->
 crosses (v+e) l src.
Proof.
 intros e Min Size (Funds & Top) Scale Mid Cap Hold.
 set (p0:=p-2) in *. pose proof Scale as (P & Q & Q3). pose proof Size as (S1 & S2 & S3). pose proof (four_pos p0). pose proof (four_pos v). pose proof (fourS v) as Sv.
 assert (Pe:p4 e=(64*p4 (z3 q p0))%Z) by (unfold e,sizeD;rewrite p4plus;reflexivity).
 assert (Ee:q+p0+5=e) by (unfold e,sizeD,z3;lia). assert (Ep:power p=(64*(16*p4 p0))%Z) by (rewrite power_unit;replace p with (2+p0) by (unfold p0;lia);rewrite p4plus;reflexivity).
 destruct (cross_dead 5 (S p0) KE K1 p0 1 q _ _ KV 1 (q+p0+5) _ ltac:(lia) ltac:(lia) (cross_cost p0 q ltac:(lia) ltac:(lia)) ltac:(discriminate) (middle_margin q p0 I Q Mid)
  ltac:(replace (q+p0+5) with (3+(q+S (S p0))) by lia;reflexivity)) as (len & st & Step & Good & _ & _ & Len).
 pose proof (paid4_eq (S p0)) as Pay. rewrite fourS in Pay,Len. rewrite Ee in Good.
 pose proof (compare_p4 (7+v) e ltac:(lia)) as Ev. pose proof (compare_p4 (3+q) (v+e) ltac:(lia)) as C1. pose proof (compare_p4 (6+p0) (v+e) ltac:(lia)) as C2. pose proof (compare_p4 (3+e) (v+e) ltac:(lia)) as C3.
 rewrite p4plus in Ev,C1,C2,C3. change (p4 7) with 16384%Z in Ev. change (p4 6) with 4096%Z in C2. change (p4 3) with 64%Z in C1,C3.
 assert (Eq:train Short p b (right_at j v)=train Short (S (S p0)) b (right_at j v)) by (f_equal;unfold p0;lia).
 rewrite Eq in Hold.
 destruct (open_gap (p4 (S p0)) (p4 (S v)) KV 1 e _ _ (train Short (S (S p0)) 0) (paid4 (S p0)) len st B l b (right_at j v) src ltac:(rewrite fourS;lia) (fun _=>eq_refl)
   Good Step ltac:(lia) ltac:(lia) ltac:(unfold lin3xs6_rel.keep;cbn [isV];lia) Hold) as (Hd & V & mid & Walk & Next & M).
 destruct (far_leaf j v e _ _ (B+len+(b-paid4 (S p0))) l mid Min Size (bres_lt _) M ltac:(lia) Next) as (s & w & x & dst & A & Pd & Run & Out).
 exists s,w,x,dst. exact (conj A (conj Pd (conj (evstep_progress_trans _ _ _ _ Walk Run) Out))).
Qed.
End lin3e626_cross.

Module lin3x75_room.
Import lin3e223_place lin3e92_crossz lin3e92_inv lin3e83_law lin3e35_kap lin3h94_tail lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent upperP.
Lemma refused_token ka i t :
 3<=ka -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z -> (tokJ ka (i+2) (t+2)<capK ka)%Z.
Proof.
 intros K E P. replace (t+2) with (2+t) by lia.
 assert (E2:(0<=lin3e134_tok.expZ (i+2) (2+t))%Z) by (unfold lin3e134_tok.expZ,expOK in *;lia).
 pose proof (lin3e134_tok.cross_Y ka K (i+2) (2+t) E2) as C.
 rewrite (lin3e105_model.Yq_shift ka i (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) in C.
 destruct (Z.lt_ge_cases (tokJ ka (i+2) (2+t)) (capK ka)) as [L|L];[exact L|].
 apply C in L. lia.
Qed.
Lemma cap_small ka : (capK ka=8*p4 (PK ka)+27)%Z.
Proof.
 unfold capK. rewrite lin3e83_law.p2_pow,p4_eq.
 replace (4*pK ka+7)%Z with (3+2*Z.of_nat (PK ka))%Z by (unfold pK,PK;lia).
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
(* A refused contact takes less than 11*4^PK from the gap. So one bound
   on the gap gives the room and leaves a lean gap above its floor. *)
Lemma refused_room ka i t g :
 3<=ka -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z ->
 (12*p4 (PK ka)+64<=Z.of_N g)%Z -> exactRoom ka i t g /\ (p4 (P0K ka)<=Z.of_N (leanGap ka i t g))%Z.
Proof.
 intros K E P G. unfold exactRoom,leanGap.
 pose proof (refused_token ka i t K E P) as C. rewrite cap_small in C.
 pose proof (Z.mul_div_le (tokJ ka (i+2) (t+2)-14) 3 ltac:(lia)) as Q.
 pose proof (lin3e216_room.compare_p4 (P0K ka) (PK ka) ltac:(unfold PK;lia)) as W.
 clear - C G Q W. split;[lia|]. rewrite Z2N.id by lia. lia.
Qed.
Local Opaque upperP.
End lin3x75_room.
