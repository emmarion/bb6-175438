(* What a visit leaves in a slot is a list of trains and frozen words, and one law reads it from every front. *)
From L3 Require row_ascent_walk.
From L3 Require row_ascent.
From L3 Require row_order row_toll.
From L3 Require Import row_gaps token_balance.
From L3 Require trail_broad margin_range reading_step slot_law register_cost level_kind size_costs train_step word_older rung_need rung_step
 row_after_cut.
From L3 Require Import visit_step row_visit frozen_word slot_unit strip_visit margin_law.
From L3 Require frozen_contact_table.
From Coq Require Import List Lia ZArith.
From BusyCoq Require Import Individual62.
From L3 Require register_state register_residue.
Import register_cost row_visit register_state register_residue train_step frozen_contact_table word_older level_kind rung_step.
Import ListNotations.
Local Open Scope nat_scope.
Import strip_visit row_after_cut slot_law.
Definition oldCells P (b:option N) := match b with None=>0 | Some _=>2*P+5 end.
(* Behind the markers both readers do the same: the short word, directly or from the exceptional rung,
   and then the older word, if there is one. *)
Theorem word_read (b:bool) P0 x P p g r v w s : let n:=p+(if b then 2 else 3)+oldCells P v in
 x<=1 -> 1<=w -> 128<=P0 -> 128<=P -> Pnx P<=regSize P0 w -> 6<=p<=2*P+2 ->
 match v with None=>r=3 | Some sv=>(r=1 \/ r=3) /\ paid FromOdd P sv 3 end ->
 room_side b P p g r \/ p=2*P+2 /\ v<>None /\ rungB b P g ->
 stands P0 x (if b then F1 else FE) w 0 s ->
 exists o l e,StepM s o l e /\ stands P0 x (match v with None=>F1 | Some _=>FV end) (w+n) 3 e /\
  forall T,WOv (S p) *> [S0]^^(N.to_nat g) *> tapeB P v T=o T.
Proof.
 intros n X R P1 L PQ Pp Old Ready M. destruct Ready as [Fit|(Ep & Wn & Rung)].
 - destruct (slot_fit.direct_word b P0 x P p g r w s X R L PQ (proj1 Pp) ltac:(unfold Pnx;lia) Fit M) as (d & S1 & D).
   destruct v as [sv|].
   + destruct Old as (Rr & Paid). pose proof (size_up P0 P0 w (w+p+(if b then 2 else 3)+2*P+3) (le_n _) ltac:(lia)) as Up.
     destruct (older_word P0 F1 x P (w+p+if b then 2 else 3) r d sv 3 X ltac:(lia) ltac:(lia) (Nat.le_trans _ _ _ PQ Up) ltac:(tauto) Paid D) as (e & E & Out).
     do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ S1 E)|]. split;[|intro T;rewrite frozen_block.wov_fzB,row_after_cut.frozen_view by lia;reflexivity].
     unfold n;cbn [oldCells]. rewrite !Nat.add_assoc. unfold wordGrowth in Out. rewrite Nat.add_assoc in Out. exact Out.
   + subst r. do 2 eexists. exists d. split;[exact S1|]. split;[unfold n;cbn [oldCells];rewrite Nat.add_0_r,Nat.add_assoc;exact D|intro T;apply frozen_block.wov_fzB;lia].
 - destruct v as [sv|];[|contradiction]. destruct Old as (_ & Cg & W & Z0). destruct Rung as (j & CB). rewrite <-Ep in CB.
   pose proof (Nat.le_max_l P0 (roomOf w):P0<=regSize P0 w) as PA. unfold stands in M. set (A:=regSize P0 w) in *.
   cbn [train_size] in Cg,W,Z0. replace (2*P+3) with (p+1) in * by lia. destruct Cg as (_ & _ & J).
   destruct (ladder_step b (Z.of_nat w) A p j x w s g sv X ltac:(lia)
     ltac:(unfold Pnx in PQ;lia) ltac:(unfold Pnx in PQ;lia) CB J (margin_range.ranged_up _ _ _ PQ W) M)
     as (A2 & a & S2 & Out). rewrite Z0 in Out.
   do 2 eexists. exists a. split;[exact S2|]. split.
   + replace (w+rung_need.topB b p+p+6) with (w+n) in Out by (clear - Ep;unfold n,rung_need.topB;cbn [oldCells];destruct b;lia). exact (stand P0 w A x FV (w+n) 3 a R ltac:(unfold n;lia) PA Out).
   + intro T. rewrite frozen_block.wov_fzB,row_after_cut.frozen_view by lia. unfold onTwo.
     replace (p+1) with (2*P+3) by lia. reflexivity.
Qed.


(* ---- one law for all that a visit leaves in a slot *)
Import reading_step margin_range visit_step margin_law word_older train_step.
Local Opaque BQ.
(* ---- the law of the way back *)
(* What a register meets behind its head, one object after the other: a saved marker, a train of size K with the gap behind it, the older word
   of a row P, and the short word of a fallen register with the older word behind it, if there is one. *)
Inductive obj := Mark (g:N) | Trn (K:nat) (g:N) | Word (P:nat) (g:N) | Fall (P p:nat) (g:N) (b:option N).
Definition objTape u (T:side) := match u with
 | Mark g=>trailR [g] T | Trn K g=>tapeA K (Some g) T | Word P g=>tapeB P (Some g) T | Fall P p g b=>WOv (S p) *> [S0]^^(N.to_nat g) *> tapeB P b T end.
Definition tapeOf l T := fold_right objTape T l.
Definition objCells u := match u with Mark _=>1 | Trn K _=>K+2 | Word P _=>2*P+5 | Fall P p _ b=>p+2+oldCells P b end.
Definition cellsOf l := list_sum (List.map objCells l).
(* A word can take one cell more. *)
Definition wordsOf l := list_sum (List.map (fun u=>match u with Mark _ | Trn _ _=>0 | _=>1 end) l).
(* The front and the last digit behind an object. *)
Definition behind st u := let '(fr,c):=st in match u with
 | Mark g=>(markFront fr c,markRes fr c g) | Trn _ g=>(behindTrain fr,rN g) | Word _ _=>(behindWord fr,3) | Fall _ _ _ b=>(match b with None=>F1 | Some _=>FV end,3) end.
Section List.
(* The size at the start. *)
Variable P0:nat.
Definition ready w st u := let '(fr,c):=st in match u with
 | Mark g=>ranged (regSize P0 w) g /\ (fr=FV -> 1<=c<=3)
 | Trn K g=>1<=K<=S (regSize P0 w) /\ (c=2 \/ fr=F1 /\ c=4) /\ ranged (regSize P0 (w+K)) g
 | Word P g=>128<=P /\ Pnx P<=regSize P0 (w+2*P+3) /\ (fr=FE \/ c=1 \/ c=3 \/ fr=F1 /\ c=5) /\ paid (rowOf fr c) P g 3
 | Fall P p g b=>128<=P /\ Pnx P<=regSize P0 w /\ c=0 /\ 6<=p<=2*P+2 /\ exists r side,fr=(if side:bool then F1 else FE) /\
    match b with None=>r=3 | Some g=>(r=1 \/ r=3) /\ paid FromOdd P g 3 end /\ (strip_visit.room_side side P p g r \/ p=2*P+2 /\ b<>None /\ strip_visit.rungB side P g) end.
Fixpoint readable w st l := match l with [] => True | u::l=>ready w st u /\ readable (w+objCells u) (behind st u) l end.
End List.
Lemma ready_more P0 P1 w w1 st u : P0<=P1 -> w<=w1 -> ready P0 w st u -> ready P1 w1 st u.
Proof.
 intros A W. pose proof (fun a b=>size_up P0 P1 a b A) as Up. destruct st as [fr c],u as [g|K g|P g|P p g b];cbn [ready].
 - intros (B & C). exact (conj (ranged_up _ _ _ (Up _ _ W) B) C).
 - pose proof (Up w w1 W). intros (B & C & D). split;[lia|]. exact (conj C (ranged_up _ _ _ (Up (w+K) (w1+K) ltac:(lia)) D)).
 - specialize (Up (w+2*P+3) (w1+2*P+3) ltac:(lia)). intros (B & C & D). split;[exact B|]. split;[lia|exact D].
 - specialize (Up w w1 W). intros (B & C & D). split;[exact B|]. split;[lia|exact D].
Qed.
Lemma readable_more P0 P1 l : P0<=P1 -> forall w w1 st,w<=w1 -> readable P0 w st l -> readable P1 w1 st l.
Proof.
 intros A. induction l as [|u l IH];intros w w1 st W F;[exact I|].
 split;[exact (ready_more _ _ _ _ _ _ A W (proj1 F))|exact (IH (w+objCells u) (w1+objCells u) _ ltac:(lia) (proj2 F))].
Qed.
Section Read.
Variable P0:nat.
Hypothesis Big:128<=P0.
Theorem obj_read x w fr c u s : x<=1 -> 1<=w -> ready P0 w (fr,c) u -> stands P0 x fr w c s ->
 exists o n e y,StepM s o n e /\ (let '(fr',c'):=behind (fr,c) u in stands P0 x fr' y c' e) /\ w+objCells u<=y<=w+objCells u+wordsOf [u] /\
  forall T,objTape u T=o T.
Proof.
 intros X W R M.
 destruct u as [g|K g|P g|P p g b];cbn [ready objCells behind objTape wordsOf List.map list_sum fold_right] in *.
 - destruct R as (Gr & V). pose proof (Nat.le_max_l P0 (roomOf w):P0<=regSize P0 w) as S0L.
   destruct (mark_read fr (Z.of_nat w) x (p4 (regSize P0 w)) w c g s X ltac:(lia) (big_price (regSize P0 w) ltac:(lia)) Gr
     ltac:(intro E;specialize (V E);lia) M) as (d & T & D).
   do 2 eexists. exists d,(w+1). split;[exact (train_one _ _ _ T)|]. split;[exact (stand P0 w _ x _ (w+1) _ d W ltac:(lia) S0L D)|]. split;[lia|].
   intro U. apply trail_broad.markers.
 - destruct R as (Kb & C & Gr).
   destruct (train_read P0 fr x w c K g s X Big W Kb C Gr M) as (e & S1 & E).
   do 2 eexists. exists e,(w+K+2). split;[exact S1|]. split;[exact E|]. split;[lia|]. reflexivity.
 - destruct R as (L1 & Sz & Db & Pd).
   destruct (older_word P0 fr x P w c s g 3 X W L1 Sz Db Pd M) as (e & S1 & E).
   assert (G:2*P+5<=wordGrowth fr c P<=2*P+6) by (unfold wordGrowth;destruct fr,c as [|[|c]];lia).
   do 2 eexists. exists e,(w+wordGrowth fr c P). split;[exact S1|]. split;[exact E|]. split;[lia|]. intro T. rewrite row_after_cut.frozen_view. reflexivity.
 - destruct R as (L1 & Sz & -> & Pp & r & side & -> & Old & Ready).
   destruct (word_read side P0 x P p g r b w s X W Big L1 Sz Pp Old Ready M) as (o & n & e & S1 & E & Eq).
   do 2 eexists. exists e,(w+(p+(if side then 2 else 3)+oldCells P b)). split;[exact S1|]. split;[destruct b;exact E|]. split;[destruct side;lia|exact Eq].
Qed.
Lemma fits_next w y st u l : readable P0 w st (u::l) -> w+objCells u<=y -> readable P0 y (behind st u) l.
Proof. intros F Y. exact (readable_more P0 P0 l (le_n _) _ _ _ Y (proj2 F)). Qed.
(* The state behind a list. *)
Definition exitOf l (st:front*nat) := fold_left behind l st.
(* The way back: the register reads everything that is readable, and each object adds its cells to the width. *)
Theorem read_list x l T : x<=1 -> forall w fr c s,1<=w -> readable P0 w (fr,c) l -> stands P0 x fr w c s ->
 reads_to s (tapeOf l T) T
  (fun e=>exists fr' c' y,exitOf l (fr,c)=(fr',c') /\ w+cellsOf l<=y<=w+cellsOf l+wordsOf l /\ stands P0 x fr' y c' e).
Proof.
 intro X. induction l as [|u l IH];intros w fr c s W F M.
 { do 2 eexists. exists s. split;[exact (reading_step.StepOKL_id s)|]. split;[reflexivity|]. exists fr,c,w. split;[reflexivity|]. split;[cbn;lia|exact M]. }
 assert (Ec:cellsOf (u::l)=objCells u+cellsOf l) by reflexivity.
 assert (Ew:wordsOf (u::l)=wordsOf [u]+wordsOf l) by (unfold wordsOf;cbn [List.map list_sum fold_right];rewrite Nat.add_0_r;reflexivity). rewrite Ec,Ew in *.
 destruct (obj_read x w fr c u s X W (proj1 F) M) as (o1 & n1 & e1 & y1 & S1 & M1 & Y1 & D1).
 unfold exitOf. cbn [fold_left]. pose proof (fits_next w y1 _ u l F (proj1 Y1)) as F1. destruct (behind (fr,c) u) as [fr1 c1].
 destruct (IH y1 fr1 c1 e1 ltac:(lia) F1 M1) as (o2 & n2 & e & S2 & D2 & fr2 & c2 & y & E2 & Y2 & M2).
 do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ S1 S2)|]. split.
 - change (tapeOf (u::l) T) with (objTape u (tapeOf l T)). rewrite D1,D2. reflexivity.
 - exists fr2,c2,y. split;[exact E2|]. split;[lia|exact M2].
Qed.
End Read.
(* A register between two objects: only FV asks something of its last digit. *)
Definition enters (st:front*nat) := fst st=FV -> snd st=3.
(* From every state in A the register reads the list l at the width w, and it leaves l in a state in B. *)
Definition leads P0 w (A B:front*nat->Prop) l := forall st,A st -> readable P0 w st l /\ B (exitOf l st).
Definition good P0 w l := leads P0 w enters enters l.
Lemma leads_more P0 P1 w w1 A B l : P0<=P1 -> w<=w1 -> leads P0 w A B l -> leads P1 w1 A B l.
Proof. intros U W G st E. destruct (G st E) as (F & X). exact (conj (readable_more _ _ l U _ _ _ W F) X). Qed.
Lemma readable_app P0 a b : forall w st,readable P0 w st (a++b) <-> readable P0 w st a /\ readable P0 (w+cellsOf a) (exitOf a st) b.
Proof.
 induction a as [|u a IH];intros w st;cbn [List.app readable exitOf fold_left].
 - change (cellsOf []) with 0. rewrite Nat.add_0_r. tauto.
 - change (cellsOf (u::a)) with (objCells u+cellsOf a). rewrite Nat.add_assoc,(IH (w+objCells u) (behind st u)). unfold exitOf. tauto.
Qed.
Lemma cellsOf_app a b : cellsOf (a++b)=cellsOf a+cellsOf b. Proof. unfold cellsOf. rewrite List.map_app. apply list_sum_app. Qed.
Lemma wordsOf_app a b : wordsOf (a++b)=wordsOf a+wordsOf b. Proof. unfold wordsOf. rewrite List.map_app. apply list_sum_app. Qed.
Lemma tapeOf_app a b T : tapeOf (a++b) T=tapeOf a (tapeOf b T). Proof. apply fold_right_app. Qed.
Lemma leads_app P0 w A B C a b : leads P0 w A B a -> leads P0 (w+cellsOf a) B C b -> leads P0 w A C (a++b).
Proof.
 intros F G st E. destruct (F st E) as (F1 & X). destruct (G _ X) as (F2 & X2). split;[apply readable_app;exact (conj F1 F2)|].
 unfold exitOf in *. rewrite fold_left_app. exact X2.
Qed.
Lemma leads_nil P0 w (A B:front*nat->Prop) : (forall st,A st -> B st) -> leads P0 w A B []. Proof. intros S st E. exact (conj I (S st E)). Qed.
Definition marksOf gs := List.map Mark gs.
Lemma cellsOf_marks gs : cellsOf (marksOf gs)=length gs.
Proof. induction gs as [|g gs IH];[reflexivity|]. change (cellsOf (marksOf (g::gs))) with (1+cellsOf (marksOf gs)). rewrite IH. reflexivity. Qed.
Lemma wordsOf_marks gs : wordsOf (marksOf gs)=0.
Proof. induction gs as [|g gs IH];[reflexivity|exact IH]. Qed.
Lemma tapeOf_marks gs T : tapeOf (marksOf gs) T=trailR gs T.
Proof. induction gs as [|g gs IH];[reflexivity|]. change (trailR [g] (tapeOf (marksOf gs) T)=trailR [g] (trailR gs T)). rewrite IH. reflexivity. Qed.
Lemma slot_tape v gs l T : tapeOf (Mark v::marksOf gs++l) T=trailR [v] (trailR gs (tapeOf l T)).
Proof. rewrite <-(tapeOf_marks gs). exact (tapeOf_app (marksOf (v::gs)) l T). Qed.
(* How the register stands behind a gap of last digit r: on r, or on 4 or 5 for it on F1. It is on FV only directly behind a train or a word. *)
Definition near (any:bool) r (st:front*nat) := (snd st=r \/ fst st=F1 /\ snd st=4+r mod 2) /\ (fst st=FV -> any=true).
(* On FV a marker can be read only on a digit from 1 to 3. *)
Definition valid (A:front*nat->Prop) := forall st,A st -> fst st=FV -> 1<=snd st<=3.
Lemma enters_valid : valid enters. Proof. intros st E V. rewrite (E V). lia. Qed.
Lemma near_valid any r : (any=true -> 1<=r<=3) -> valid (near any r).
Proof. intros R st ([C|[C _]] & V) E;[rewrite C;exact (R (V E))|congruence]. Qed.
Lemma near_enters any r st : (any=true -> r=3) -> near any r st -> enters st.
Proof. intros R ([C|[C _]] & V) E;[rewrite C;exact (R (V E))|congruence]. Qed.
(* One rule for each object. *)
Lemma mark_leads P0 w A B g l : valid A -> ranged (regSize P0 w) g -> leads P0 (w+1) (near false (rN g)) B l -> leads P0 w A B (Mark g::l).
Proof.
 intros V G Next [fr c] E. pose proof (V _ E) as D. cbn [fst snd] in D.
 destruct (Next (behind (fr,c) (Mark g))) as (F & X);[|exact (conj (conj (conj G D) F) X)].
 unfold near. destruct fr,c as [|[|c]];try (specialize (D eq_refl);lia);cbn;(split;[tauto|discriminate]).
Qed.
Lemma marks_lead P0 A B r gs l : forall w,valid A -> gs<>[] -> Forall (ranged (regSize P0 w)) gs -> (forall c,endRes c gs=r) ->
 leads P0 (w+length gs) (near false r) B l -> leads P0 w A B (marksOf gs++l).
Proof.
 intros w V N G. revert w A V G. induction gs as [|g gs IH];intros w A V G R Next;[contradiction|]. inversion G as [|? ? G1 G2];subst.
 apply mark_leads;[exact V|exact G1|]. destruct gs as [|a gs];[rewrite <-(R 0) in Next;exact Next|].
 refine (IH ltac:(discriminate) (w+1) _ (near_valid false _ ltac:(discriminate)) _ (fun c=>R c) _);[revert G2;apply Forall_impl;intros b;apply ranged_up,size_up;lia|].
 rewrite <-Nat.add_assoc. exact Next.
Qed.
(* On F1 and FE the front stays, and the last marker names the digit exactly. *)
Lemma marks_head P0 gs : forall w fr c,fr<>FV -> Forall (ranged (regSize P0 w)) gs ->
 readable P0 w (fr,c) (marksOf gs) /\ exitOf (marksOf gs) (fr,c)=(fr,endRes c gs).
Proof.
 induction gs as [|g gs IH];intros w fr c N G;[exact (conj I eq_refl)|]. inversion G as [|? ? A G2];subst.
 destruct (IH (w+1) fr (rN g) N ltac:(revert G2;apply Forall_impl;intros b;apply ranged_up,size_up;lia)) as (F & X).
 assert (E:behind (fr,c) (Mark g)=(fr,rN g)) by (destruct fr;[reflexivity..|contradiction]). unfold exitOf in *. cbn [marksOf List.map readable fold_left]. rewrite E.
 split;[exact (conj (conj A (fun E=>False_ind _ (N E))) F)|exact X].
Qed.
Lemma marks_good P0 w gs : Forall (ranged (regSize P0 w)) gs -> good P0 w (marksOf gs).
Proof.
 intros G. destruct gs as [|g gs];[exact (leads_nil _ _ _ _ (fun _ E=>E))|]. rewrite <-(app_nil_r (marksOf _)).
 apply (marks_lead P0 _ _ (endRes 0 (g::gs)));[exact enters_valid|discriminate|exact G|reflexivity|apply leads_nil;intro st;apply near_enters;discriminate].
Qed.
Lemma train_leads P0 w any B K g l : 1<=K<=S (regSize P0 w) -> ranged (regSize P0 (w+K)) g ->
 leads P0 (w+(K+2)) (near true (rN g)) B l -> leads P0 w (near any 2) B (Trn K g::l).
Proof.
 intros Kb G Next [fr c] (C & _). destruct (Next (behindTrain fr,rN g)) as (F & X);[split;[left|];reflexivity|].
 exact (conj (conj (conj Kb (conj C G)) F) X).
Qed.
(* A register of size P and price y dies in front of the list l. From the toll on it leaves a whole train, and the rest of y is its gap. Below the toll it falls
   to a size K, and l must begin with a gap H: then the markers of the fall and a train of size K are left, and H loses four times what y misses and twelve more.
   In front of either stands the gap of a whole train, so the register adds P + 3 cells to l (one of them for that gap). *)
Definition deadOn P y l := if Z.leb (token_balance.tollL P) y then Trn P (Z.to_N (y-token_balance.tollL P))::l else
 match l with Mark H::r => marksOf (slot_unit.tailGs P (row_toll.fall P y) y)++Trn (row_toll.fall P y) (price_register.leanGap P y H)::r | _ => l end.
Definition dies P y l := (token_balance.tollL P<=y)%Z \/
 (y<token_balance.tollL P)%Z /\ row_order.dropAt P y (row_toll.fall P y) /\ exists H r,l=Mark H::r /\ row_order.lean_room P y H.
Theorem dead_turn P y l : 1<=P -> (0<=y)%Z -> dies P y l ->
 (forall T,row_ascent.turnsTo P y (tapeOf l T) (trailR [sixGap P] (tapeOf (deadOn P y l) T))) /\ cellsOf (deadOn P y l)=P+2+cellsOf l /\ wordsOf (deadOn P y l)=wordsOf l.
Proof.
 intros P1 Y0 D. unfold deadOn,dies in *. set (K:=row_toll.fall P y) in *. destruct D as [C|(C & (Kb & Land) & H & r & -> & Room)];destruct (Z.leb_spec (token_balance.tollL P) y);try lia.
 - split;[intro T;exact (row_ascent.toll_turn P y _ P1 ltac:(lia))|split;reflexivity].
 - rewrite cellsOf_app,wordsOf_app,cellsOf_marks,wordsOf_marks,(proj1 (slot_unit.tail_shape P K y ltac:(lia))). split;[|split;[cbn;unfold cellsOf;lia|reflexivity]].
   intro T. rewrite tapeOf_app,tapeOf_marks. unfold row_order.lean_room in Room. exact (row_ascent_walk.lean_turn P K (P-K-1) y H (tapeOf r T) (proj1 Kb) ltac:(lia) Y0 Land ltac:(lia)).
Qed.
(* A register reads this if it can pay for each gap and then reads what is left of l. *)
Theorem dead_leads P0 w B P y l : 1<=P<=regSize P0 w -> dies P y l ->
 ((token_balance.tollL P<=y)%Z -> let g:=Z.to_N (y-token_balance.tollL P) in ranged (regSize P0 (w+P)) g /\ leads P0 (w+(P+2)) (near true (rN g)) B l) ->
 (forall H r,l=Mark H::r -> (y<token_balance.tollL P)%Z -> let g:=price_register.leanGap P y H in
  (3*(token_balance.tollL P-y)+12<=64*p4 (regSize P0 w))%Z /\ ranged (regSize P0 (w+(P+1))) g /\ leads P0 (w+(P+3)) (near true (rN g)) B r) ->
 leads P0 w (near false 2) B (deadOn P y l).
Proof.
 intros Sz D Paid Lean. unfold deadOn. destruct D as [C|(C & (Kb & _) & H & r & -> & _)];destruct (Z.leb_spec (token_balance.tollL P) y);try lia.
 - destruct (Paid C) as (G & N). apply train_leads;[lia|exact G|exact N].
 - destruct (Lean H r eq_refl C) as (Gs & G & N). destruct (slot_unit.tail_shape P (row_toll.fall P y) y ltac:(lia)) as (Len & Two).
   pose proof (size_up P0 P0 w (w+length (slot_unit.tailGs P (row_toll.fall P y) y)) (le_n _) ltac:(lia)).
   apply (marks_lead _ _ _ 2);[apply near_valid;discriminate|intro E;rewrite E in Len;cbn in Len;lia|exact (slot_unit.tail_ranged P (row_toll.fall P y) y ltac:(lia) _ (proj2 Sz) ltac:(lia) Gs)|exact Two|]. rewrite Len in *.
   apply train_leads;[lia|replace (_+_+_) with (w+(P+1)) by lia;exact G|]. replace (_+_+(_+2)) with (w+(P+3)) by lia. exact N.
Qed.
Lemma dead_app P y l r : dies P y l -> dies P y (l++r) /\ deadOn P y (l++r)=deadOn P y l++r.
Proof.
 intros [C|(C & D & H & s & -> & Room)];unfold deadOn;destruct (Z.leb_spec (token_balance.tollL P) y);try lia;[exact (conj (or_introl C) eq_refl)|].
 split;[right;split;[exact C|];split;[exact D|];exists H,(s++r);exact (conj eq_refl Room)|cbn [List.app];rewrite <-app_assoc;reflexivity].
Qed.
Lemma word_leads P0 w any r B P g l : 128<=P -> Pnx P<=regSize P0 (w+2*P+3) -> r=1 \/ r=3 -> (forall fr,paid (rowOf fr r) P g 3) ->
 leads P0 (w+(2*P+5)) (near true 3) B l -> leads P0 w (near any r) B (Word P g::l).
Proof.
 intros L1 Sz R Paid Next [fr c] (C & _). cbn [fst snd] in C. specialize (Paid fr).
 destruct (Next (behindWord fr,3)) as (F & X);[split;[left|];reflexivity|]. split;[split;[|exact F]|exact X]. cbn [ready].
 split;[exact L1|]. split;[exact Sz|]. destruct C as [->|[-> ->]];[split;[tauto|exact Paid]|].
 split;[right;right;right;split;[reflexivity|destruct R as [-> | ->];reflexivity]|exact Paid].
Qed.
(* An older word b of a row P, if there is one, behind a gap of last digit r: its price is paid from every front. *)
Definition older P (b:option N) := match b with None=>[] | Some g=>[Word P g] end.
Definition oldAt P r (b:option N) := match b with
 | None => r=3 | Some g => (r=1 \/ r=3) /\ forall fr,paid (rowOf fr r) P g 3 end.
Lemma older_tape P b T : tapeOf (older P b) T=tapeB P b T. Proof. destruct b;reflexivity. Qed.
Lemma old_paid P g : paid FromOdd P g 3 -> oldAt P 3 (Some g).
Proof. intro Pd. split;[right;reflexivity|]. intros [];exact Pd. Qed.
Lemma old_word P r b : slot_law.wordAt P r b -> oldAt P r b.
Proof.
 intros W. destruct b as [g|];[|exact W]. destruct W as (-> & Pb & Ch & Rb). split;[left;reflexivity|].
 intro fr. rewrite <-Rb. exact (price_paid (rowOf fr 1) P g Ch Pb ltac:(destruct fr;discriminate)).
Qed.
(* What may stand behind a gap of last digit r of a row P, at any size from Pnx P on. *)
Definition follows P any r l := forall P0 w,Pnx P<=regSize P0 w -> leads P0 w (near any r) enters l.
Lemma size_next P P0 w x : Pnx P<=regSize P0 w -> Pnx P<=regSize P0 (w+x).
Proof. intro S. pose proof (size_up P0 P0 w (w+x) (le_n _) ltac:(lia)). lia. Qed.
Lemma follows_older P any r b : 128<=P -> oldAt P r b -> follows P any r (older P b).
Proof.
 intros L Old P0 w Sz. destruct b as [g|];[|apply leads_nil;intro st;apply near_enters;intros _;exact Old].
 apply word_leads;[exact L|rewrite <-Nat.add_assoc;exact (size_next _ _ _ _ Sz)|exact (proj1 Old)|exact (proj2 Old)|].
 apply leads_nil. intro st. apply near_enters. reflexivity.
Qed.
Lemma follows_marks P any r q gs l : gs<>[] -> Forall (ranged (Pnx P)) gs -> (any=true -> 1<=r<=3) -> (forall c,endRes c gs=q) ->
 follows P false q l -> follows P any r (marksOf gs++l).
Proof.
 intros N G R Last Next P0 w Sz. apply (marks_lead P0 _ _ q gs l w (near_valid any r R) N);[|exact Last|exact (Next P0 _ (size_next _ _ _ _ Sz))].
 exact (Forall_impl _ (fun a=>ranged_up _ _ a Sz) G).
Qed.
Lemma follows_train P any K g l : 1<=K<=P -> ranged (Pnx P) g -> follows P true (rN g) l -> follows P any 2 (Trn K g::l).
Proof.
 intros Kb G Next P0 w Sz. apply train_leads;[unfold Pnx in Sz;lia|exact (ranged_up _ _ g (size_next _ _ _ _ Sz) G)|exact (Next P0 _ (size_next _ _ _ _ Sz))].
Qed.
(* The short word of a fallen register, of size p, behind markers of last digit 0, with the rest z of the fee and the older word behind it. *)
Lemma follows_fall P gs p z b r q : 128<=P -> Forall (ranged (Pnx P)) gs -> (forall c,endRes c gs=0) -> 6<=p<=2*P+2 -> oldAt P r b ->
 (forall side,strip_visit.room_side side P p z r \/ p=2*P+2 /\ b<>None /\ strip_visit.rungB side P z) -> follows P false q (marksOf gs++[Fall P p z b]).
Proof.
 intros Fo G Zero Pb Old Ready P0 w Sz [fr c] (_ & V). cbn [fst] in V.
 destruct (marks_head P0 gs w fr c ltac:(intro E;discriminate (V E)) (Forall_impl _ (fun a=>ranged_up _ _ a Sz) G)) as (F & X). rewrite Zero in X.
 rewrite readable_app,X. unfold exitOf in *. rewrite fold_left_app,X. split;[split;[exact F|split;[|exact I]]|intros _;reflexivity].
 split;[exact Fo|]. split;[exact (size_next _ _ _ _ Sz)|]. split;[reflexivity|]. split;[exact Pb|].
 exists r. destruct fr;[exists false|exists true|discriminate (V eq_refl)];(split;[reflexivity|split;[|apply Ready]]);(destruct b;[exact (conj (proj1 Old) (proj2 Old F1))|exact Old]).
Qed.
(* A slot: its first gap v is one more marker, and l is what stands behind it. *)
Definition slotFits P v l := ranged (Pnx P) v /\ follows P false (rN v) l /\ wordsOf l<=1.
Theorem slot_good P v l : N.to_nat 512<=P -> slotFits P v l -> good 0 (Pnx P+P/8+1) (Mark v::l).
Proof.
 intros Fo (G & Next & _). pose proof (size_eighth 0 P (Pnx P) (Pnx P+P/8+1) Fo (le_n _) ltac:(lia)) as Sz.
 exact (mark_leads _ _ _ _ _ _ enters_valid (ranged_up _ _ v Sz G) (Next 0 _ (size_next _ _ _ _ Sz))).
Qed.
(* The slot of a paid row: a bare gap, or a fee behind the train of its size. *)
Definition slotTail P (v:visit_slot.slot) := let '(_,a,b):=v in match a with None=>older P b | Some y=>Trn P y::older P b end.
(* The slot holds as many turns of P+3 cells as its phase says, less one cell for each object behind the first gap. *)
Lemma tail_cells P v : cellsOf (slotTail P v)+length (slotTail P v)=visit_slot.phaseR v*(P+3) /\ wordsOf (slotTail P v)<=1 /\ length (slotTail P v)<=2.
Proof. destruct v as [[G [a|]] [b|]];cbn;lia. Qed.
(* The last gap of the slot, in front of the older word. *)
Definition endGap (v:visit_slot.slot) := let '(G,a,_):=v in match a with None=>G | Some g=>g end.
Lemma slot_follows P any G a b : 128<=P -> (a<>None -> G=sixGap P) -> ranged (Pnx P) (endGap (G,a,b)) -> oldAt P (rN (endGap (G,a,b))) b ->
 ranged (Pnx P) G /\ follows P any (rN G) (slotTail P (G,a,b)).
Proof.
 intros L Six Gap Old. destruct a as [g|];cbn [endGap slotTail] in *;[|exact (conj Gap (follows_older _ any _ b L Old))].
 rewrite Six by discriminate. split;[exact (trail_broad.six_bound P (Pnx P) ltac:(unfold Pnx;lia))|]. rewrite (margin_range.six_res P:rN (sixGap P)=2).
 apply (follows_train P);[lia|exact Gap|exact (follows_older _ true _ b L Old)].
Qed.
(* A readable slot has such a last gap. *)
Lemma paid_end P G a b : 128<=P -> slotOK P (G,a,b) -> (a<>None -> G=sixGap P) /\ ranged (Pnx P) (endGap (G,a,b)) /\ oldAt P (rN (endGap (G,a,b))) b.
Proof.
 intros L W. pose proof (slot_law.unit_low P b). pose proof (big_price P L). destruct a as [g|];cbn [slotOK endGap] in *;unfold unitOK in W.
 - destruct W as (-> & Price & Old). split;[reflexivity|]. split;[unfold ranged;lia|exact (old_word P _ b Old)].
 - split;[intro N;contradiction (N eq_refl)|]. split;[unfold ranged;lia|exact (old_word P _ b (proj2 (proj2 W)))].
Qed.
Lemma paid_slot P v : 128<=P -> slotOK P v -> slotFits P (fst (fst v)) (slotTail P v).
Proof.
 intros L W. destruct v as [[G a] b]. destruct (paid_end P G a b L W) as (Six & Gap & Old). destruct (slot_follows P false G a b L Six Gap Old) as (Rg & Next).
 exact (conj Rg (conj Next (proj1 (proj2 (tail_cells P (G,a,b)))))).
Qed.
(* What n turns at the slot v leave: a first gap g and a list l, longer by P+3 cells for each turn. Without a turn it is the slot itself. *)
Definition slotAfter P v n g l := slotFits P g l /\ cellsOf l=n*(P+3)+cellsOf (slotTail P v).
