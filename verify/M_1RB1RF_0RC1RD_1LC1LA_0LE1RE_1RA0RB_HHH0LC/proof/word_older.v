(* The older frozen word behind a slot is read from any front by one law. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require slot_law frozen_contact_table frozen_train margin_range price_register reading_step reading_table register_jump register_residue
 register_state row_after_cut row_order row_prefix row_turns size_costs suffix_cross train_left train_step root_row.
From L3 Require Import child_enter frozen_word margin_law row_table row_visit size_row token_balance visit_step.
Import ListNotations.
Import row_table register_residue row_after_cut register_state price_register size_costs reading_table reading_step margin_law train_step
 margin_range train_left frozen_word visit_step register_jump frozen_contact_table row_visit size_row frozen_train List suffix_cross row_turns.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Lemma marker_room d :
 RegA (dP d) -> (4*dM d<=p4 (dP d))%Z -> (dM d<=AP (dP d))%Z.
Proof.
 intros [L _] D. rewrite (AP_R _ L).
 pose proof (A_big _ L). pose proof (L_A (dP d)). lia.
Qed.
Local Opaque BQ.
(* A train of K markers and its payment g, from any front: K+2 cells, and the register stands on FE if it came from F1 and on FV otherwise. *)
Definition behindTrain fr := match fr with F1=>train_step.FE | _=>FV end.
Theorem train_read P0 fr x w c K g s :
 x<=1 -> 128<=P0 -> 1<=w -> 1<=K<=S (regSize P0 w) -> c=2 \/ fr=F1 /\ c=4 ->
 ranged (regSize P0 (w+K)) g -> stands P0 x fr w c s ->
 exists a,reading_step.StepOKL s (train_left.train Long K (N.to_nat g)) (register_cells.tlenN (dtsN K)+(15+N.to_nat g)) a /\ stands P0 x (behindTrain fr) (w+K+2) (rN g) a.
Proof.
 intros X P1 W1 Kb C G H. pose proof (Nat.le_max_l P0 (roomOf w):P0<=regSize P0 w) as LY. pose proof (Nat.le_max_l P0 (roomOf (w+K)):P0<=regSize P0 (w+K)) as LQ.
 destruct (train_front (Z.of_nat w) (regSize P0 w) x K X ltac:(lia) (big_price (regSize P0 w) ltac:(lia)) fr w c s ltac:(lia) ltac:(intros ->;destruct C as [->|[C _]];[lia|discriminate C]) H) as (a & E & A).
 replace (behindTrain fr) with (behindTrain (trainFront fr c)) by (destruct C as [->|[-> ->]];[destruct fr|];reflexivity).
 assert (F:trainFront fr c<>FV) by (destruct fr,c as [|[|c]];discriminate). set (f:=trainFront fr c) in *. clearbody f.
 apply (lifted P0 _ w (w+K) _ _ (lag f x+(w+K)) _ _ LY ltac:(lia) ltac:(lia)) in A.
 destruct (read_low (Z.of_nat (w+K)) (p4 (regSize P0 (w+K))) _ _ _ 2 a Long g (fK (behindTrain f)) (headDigit (behindTrain f) x) (lag (behindTrain f) x+(w+K+2)) (rN g) ltac:(lia) (big_price (regSize P0 (w+K)) ltac:(lia)) ltac:(lia) A G
   ltac:(clear - X F;destruct f,x as [|[|x]];try contradiction;try lia;cbn;do 3 f_equal;lia)) as (d & V & M & _).
 exists d. exact (conj (train_ok Long _ _ _ _ _ E V) (stand P0 (w+K) _ x _ (w+K+2) _ d ltac:(lia) ltac:(lia) LQ M)).
Qed.
(* The same at the scale of the width w, which grows with the cells read. *)
Theorem word_front t P0 x w b p g s : let u:=train_size t p in let n:=wakeNeed u p in
 x<=1 -> 1<=w -> 128<=regSize P0 w -> 1<=p -> 1<=u<=S (regSize P0 w) ->
 (Z.of_N (6*LpN u)+40<=32*p4 (regSize P0 w))%Z -> charge p u g ->
 ranged (regSize P0 (w+p)) (g-n) -> (forall d,bokP b d -> accepts t d) ->
 stands P0 x (sourceF t) w b s -> exists a,reads_word s p g a /\ stands P0 x (leaveF t) (w+p+growF t) (rN (g-n)) a.
Proof.
 intros u n X W1 LA P1 U Top G Gp Acc H.
 assert (Sz:w+p<=sizeOf (contact t) (headDigit (sourceF t) x) (lag (sourceF t) x+w)+u) by (unfold u in *;clear - X P1 U;destruct t,x as [|[|x]];try lia;cbn in U |- *;lia).
 destruct (read_frozen (Z.of_nat w) (Z.of_nat (w+p)) (regSize P0 w) (p4 (regSize P0 (w+p))) t x w b p s g X
   ltac:(lia) ltac:(lia) LA (big_price (regSize P0 (w+p)) ltac:(pose proof (size_up P0 P0 w (w+p) (le_n _) ltac:(lia));lia)) U Top G Gp Acc
   (fun k j a=>lifted P0 _ w (w+p) k j _ 2 a (Nat.le_max_l _ _) ltac:(lia) Sz) H) as (a & E & M).
 exists a. split;[exact E|]. apply (stand P0 (w+p) (regSize P0 (w+p)));[clear - W1;lia|clear - W1 P1;destruct t;cbn [growF];lia|apply Nat.le_max_l|exact M].
Qed.
(* The older word of a level P has size 2P+3. A register reads it from any front: FE asks nothing of its last digit b, F1 and FV want 1 or 3,
   and F1 takes 5 for "1 or 3". The digit only decides the width on FV. The gap behind the word first pays the cells that the contact takes.
   What they cost depends only on the length of the train that the contact leaves, and it has the same residue for every row. *)
(* the gap g pays the debit, the rest pays the reading at the level above and has residue c *)
Definition paid t P g c := let p:=2*P+3 in let n:=wakeNeed (train_size t p) p in charge p (train_size t p) g /\ ranged (Pnx P) (g-n) /\ rN (g-n)=c.
Definition rowOf fr b := match fr,b with train_step.FE,_=>FromE | train_step.F1,_=>FromOdd | FV,1=>FromV1 | FV,_=>FromV3 end.
Definition behindWord fr := match fr with F1=>FV | _=>F1 end.
Definition wordGrowth fr b P := 2*P+match fr,b with F1,_ | FV,1=>5 | _,_=>6 end.
Theorem older_word P0 fr x P w b s g c :
 x<=1 -> 1<=w -> 128<=P -> Pnx P<=regSize P0 (w+2*P+3) -> fr=train_step.FE \/ b=1 \/ b=3 \/ fr=F1 /\ b=5 ->
 paid (rowOf fr b) P g c -> stands P0 x fr w b s ->
 exists a,BRead s P g a /\ stands P0 x (behindWord fr) (w+wordGrowth fr b P) c a.
Proof.
 intros X W1 L PQ Db (G & Gp & <-) H.
 assert (Aq:2*P+4<=regSize P0 w).
 { clear - PQ. unfold regSize,roomOf,Pnx in *. pose proof (Nat.div_mod_eq w 64). pose proof (Nat.mod_upper_bound w 64 ltac:(lia)).
   pose proof (Nat.div_mod_eq (w+2*P+3) 64). pose proof (Nat.mod_upper_bound (w+2*P+3) 64 ltac:(lia)). lia. }
 set (t:=rowOf fr b) in *. set (p:=2*P+3) in *.
 assert (Row:fr=train_step.FE /\ t=FromE \/ fr=F1 /\ t=FromOdd \/ fr=FV /\ (b=1 /\ t=FromV1 \/ b=3 /\ t=FromV3)).
 { unfold t. destruct fr;[left;auto|right;left;auto|]. do 2 right. split;[reflexivity|]. destruct Db as [D|[->|[->|[D _]]]];try discriminate D;auto. }
 assert (C:forall d,bokP b d -> accepts t d).
 { intros d D. unfold bokP in D. destruct Row as [(_ & ->)|[(-> & ->)|(_ & [(-> & ->)|(-> & ->)])]];cbn [accepts];[exact I| | |];try lia.
   destruct Db as [Z0|[->|[->|[_ ->]]]];[discriminate Z0| | |];lia. }
 assert (F:sourceF t=fr /\ leaveF t=behindWord fr /\ w+p+growF t=w+wordGrowth fr b P /\ 2*P+2<=train_size t p<=p).
 { unfold p,wordGrowth. clear - Row. destruct Row as [(-> & ->)|[(-> & ->)|(-> & [(-> & ->)|(-> & ->)])]];cbn [sourceF leaveF behindWord growF train_size];repeat split;lia. }
 destruct F as (F1' & F2 & F3 & Us). rewrite <-F2,<-F3. rewrite <-F1' in H. set (u:=train_size t p) in *.
 pose proof (L_A u) as S2. pose proof (compare_p4 u p (proj2 Us)).
 pose proof (compare_p4 (S p) (regSize P0 w) ltac:(unfold p;lia)) as Top. rewrite fourS in Top. pose proof (compare_p4 _ _ PQ). pose proof (big_price p ltac:(unfold p;lia)).
 replace (w+2*P+3) with (w+p) in * by (unfold p;lia).
 exact (word_front t P0 x w b p g s X W1 ltac:(lia) ltac:(unfold p;lia) ltac:(fold u;unfold p in *;lia) ltac:(fold u;lia) G (ranged_up _ _ _ PQ Gp) C H).
Qed.
(* One price serves every front: two wakes differ by nothing or by 8·4^p. *)
Lemma price_paid t P g : ChSz P -> priceB P g -> t<>FromEven -> paid t P g (residueB P g).
Proof.
 intros Ch Pb Ne. destruct (slot_law.word_charges P) as (E & F & _). unfold priceB in Pb.
 pose proof (four_pos (2*P+3)) as Pp.
 pose proof (usual_need (train_size t (2*P+3)) (2*P+3) (child_length _ Ch)) as En.
 set (n:=wakeNeed (train_size t (2*P+3)) (2*P+3)) in *.
 assert (D:(Z.of_N n=Z.of_N (frozenCost P) \/ Z.of_N n=Z.of_N (frozenCost P)+8*p4 (2*P+3))%Z).
 { rewrite <-F,En. unfold frozenCost. destruct t;cbn [train_size];try contradiction;replace (2*P+3-1) with (2*P+2) by lia;auto. }
 split;[|split;[unfold ranged;fold n;lia|]].
 - split;[|split;[|fold n;lia]];destruct t;cbn [train_size];lia.
 - fold n. unfold residueB,rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod. change (Z.of_N 4) with 4%Z. lia.
Qed.
Local Transparent BQ.
(* At the tenth visit the lower row carries the new arrival u: five markers, a slot with its fee y and the older word g, and the loose row.
   Every gap has its range, and the last digit of the fee tells that the word follows. *)
Definition holdAt P w : Prop := let C:=Pnx P in exists gs y g u,w=(gs++[visit_step.sixGap P],Some y,Some g)::row_turns.singleton C u /\ RegA P /\
 length gs=5 /\ Forall (ranged P) gs /\ ranged (2*P+3) y /\ slot_law.wordAt P (rN y) (Some g) /\ ranged (2*C+1) (Z.to_N (u-token_balance.tollL C)).

Import row_after_cut row_turns.
(* The contact row has made its call, and the next row stands in front of it with the seed u. Three quiet visits more, and
   at date ten the ledger, both fees and the child are fixed. *)
Theorem contact_plan d r U p v u :
 let P:=dP d in let C:=Pnx P in
 row_prefix.rowPrefix d r U -> 9<=U -> 20<=p -> p+6<=S C -> about (p+S C+1) v -> row_order.seeds C v u ->
 exists w,climbs P (rowIn d r) 7 3 (rowAt d r 7 (keptAt d r 3,None,None) (row_turns.singleton C u)) w /\ holdAt P w.
Proof.
 intros P C Paid HU L H [V1 V2] Seed. pose proof (proj1 Paid) as A. pose proof (root_last_turn.plain_size _ _ A) as R.
 rewrite Nat.add_1_r,register_size.fourS in V2. pose proof (register_size.four_pos (p+S C)) as P0.
 pose proof (slot_edge.call_rich d r 3 (slot_edge.paid_call d r U 3 Paid ltac:(lia))) as Rich.
 destruct (slot_edge.row_run d r 7 3 (keptAt d r 3,None,None) (row_turns.singleton C u) (fun i I=>row_prefix.ordinary_paid d r U i Paid ltac:(lia)) (bare_roomy P _ R Rich) eq_refl (le_n _)) as (Rest & _).
 eexists. split;[exact Rest|].
 pose proof (visit_slot.max_width d) as M.
 assert (Prices:forall i,3<i<10 -> earlyPrice P (rowPrice d r i)).
 { intros i I. exact (paid_early d r U i Paid ltac:(lia)). }
 pose proof (proj1 (proj2 A)) as M4.
 destruct (slot_law.slot_any d r 3 (row_prefix.shorter d r U 5 Paid ltac:(lia)) (early_call P _ (proj1 R) (Prices 6 ltac:(lia))) 3 (le_n _) (fun i I=>low_cap P _ (proj1 R) (Prices i ltac:(lia))))
  as (_ & (FA & _) & Word).
 destruct (Prices 8 ltac:(lia)) as (B0 & B1 & _). destruct (Prices 9 ltac:(lia)) as (C0 & C1 & _).
 pose proof (proj2 (proj1 (slot_law.fee_law P R M4 (rowPrice d r 8) (rowPrice d r 9) ltac:(lia) ltac:(lia)))) as SC.
 pose proof (proj1 (slot_law.word_charges P)) as Sm. cbv zeta in Sm. pose proof (train_step.big_price P ltac:(pose proof (proj1 (proj1 R));lia)) as Low.
 destruct (row_after_cut.original_prices d r 10 A ltac:(lia)
    (Z.le_trans _ _ _ (proj2 (proj2 (row_prefix.shorter _ _ _ 9 Paid HU))) (marker_room d R M))) as [Len Gs].
 do 3 eexists. exists u. split;[reflexivity|]. split;[exact R|]. split;[exact Len|]. split;[exact Gs|].
 split;[split;[refine (Z.le_trans _ (p4 P) _ _ FA);clear - Low;lia|rewrite Sm;refine (Z.le_trans _ _ _ SC _);clear - B0 B1;nia]|]. split;[exact Word|].
 pose proof (register_size.compare_p4 (7+(p+S C)) (3+(2*C+1)) ltac:(lia)) as V4. rewrite (register_size.p4plus 3) in V4. change (register_size.p4 3) with 64%Z in V4. rewrite register_size.p4plus in V4. change (register_size.p4 7) with 16384%Z in V4.
 unfold row_order.seeds in Seed. fold C. unfold ranged. pose proof (register_size.compare_p4 3 C ltac:(lia)) as C3. change (register_size.p4 3) with 64%Z in C3. clear - Seed V2 V4 P0 C3. lia.
Qed.

Import row_turns.
Lemma third_len j a : a<4 -> thirdLength (localDate (S j)+a)=j.
Proof.
 intro A. unfold thirdLength,localDate. replace (5+4*S j+a-9) with (a+j*4) by lia.
 rewrite Nat.div_add by lia. rewrite (Nat.div_small a 4 A). reflexivity.
Qed.
Local Transparent returnFields.
(* The slot of a row s dates after the call at localDate (S j), for s<=3. *)
Definition phase d r j s : visit_slot.slot := advanceFields d r (localDate (S j)) s (rowGap d r j,None,None).
Theorem fields_at d r j s : s<=3 -> returnFields d r (localDate (S j)+s)=phase d r j s.
Proof.
 intro S3. unfold returnFields,phase. cbv zeta. rewrite (third_len j s ltac:(lia)).
 replace (localDate (S j)+s-localDate (S j)) with s by lia. reflexivity.
Qed.
Lemma phase_at d r u : 9<=u -> visit_slot.phaseR (returnFields d r u)=u-localDate (S (thirdLength u)).
Proof. intro U. pose proof (third_tail u U). unfold returnFields. cbv zeta. rewrite phase_inc;cbn [visit_slot.phaseR];lia. Qed.
(* Only at the first date after a call, 1 mod 4, is the slot a bare gap. *)
Lemma slot_begun d r u : 9<=u -> u mod 4<>1 -> visit_slot.phaseR (returnFields d r u)<>0.
Proof.
 intros U N Z. rewrite (phase_at d r u U) in Z. pose proof (third_tail u U). unfold localDate in *. apply N.
 replace u with (1+(2+thirdLength u)*4) at 1 by lia. exact (Nat.Div0.mod_add 1 _ 4).
Qed.
