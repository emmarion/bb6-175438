(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import d18_to_d26_hand d0_to_e18_cycle e111_conv_to_int e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e107_to_e472_return
 e17_to_e54_endl e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e318_to_i23_rows e35_to_e702_origin
 e331_to_e709_stage e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e415_to_e415_join e445_to_i49_final e478_to_e478_gen e516_to_e581_gate
 e53_to_e231_rear e556_to_i44_tape e595_to_e595_mass e84_to_e734_frozen e9_to_e16_pi e112_to_e216_room.
From L3 Require lin3b1_jump lin3e105_skel lin3e131_frzt1 lin3e707_cost lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e735_fee.
Import lin3e271_full lin3e42_fast lin3e105_skel lin3e722_place lin3e722_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma middle_band P x :
 RegA P -> (P mod 4=0)%nat -> 0<=x<=11*4^Z.of_nat P -> x mod 4=3 ->
 priceA P (middleFee P x).
Proof.
 intros R D (B & U) M. destruct (gain_band P x R B) as (J & _ & H & E).
 pose proof (paid_space P ltac:(pose proof (proj1 (proj1 R));lia)) as C.
 rewrite p4_eq in C. unfold priceA,middleFee. split.
 - rewrite Z2N.id by lia. rewrite p4_eq. lia.
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   change (Z.of_N 4) with 4. lia.
Qed.
Local Open Scope nat_scope.
End lin3e735_fee.

Module lin3e735_read.
Import lin3e9_unit lin3e42_fast lin3e41_tow lin3e38_sz.
Lemma marker_room d :
 RegA (dP d) -> (4*dM d<=4^Z.of_nat (dP d))%Z -> (dM d<=AP (dP d))%Z.
Proof.
 intros [L _] D. rewrite (AP_R _ L).
 pose proof (A_big _ L). pose proof (L_A _ L). pose proof (n_A _ L). lia.
Qed.
End lin3e735_read.

Module lin3f23_read.
Import lin3e126_read lin3f79_train lin3e105_skel lin3e714_reserve lin3e714_step lin3e714_train lin3e111_marg lin3e707_cost lin3e93_sweep.
Import lin3e17_val lin3e51_sweepv lin3e525_tick lin3f27_link.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
(* A train of K markers and its payment g, from any front: K+2 cells, and the register stands on FE if it came from F1 and on FV
   otherwise. From FV the first marker brings KE back and takes no cell. Markers gs may have been read before the train, and the register may
   be measured by a larger size Q before it reads the payment. *)
Definition behindTrain fr := match fr with F1=>FE | _=>FV end.
Theorem train_read fr r r' x Y Q w c K g s0 gs s : let e:=lag (settled fr) x+w+K in
 x<=1 -> (1<=r)%Z -> (1<=r')%Z -> 128<=Y -> 128<=Q -> 1<=K<=S Y -> c=2 \/ fr=F1 /\ c=4 ->
 (fr=FV -> (BQ (lag fr x+w)<=Z.of_N (sixGap (K-1)))%Z) ->
 (forall k h a,margin r (p4 Y) k h e 2 a -> margin r' (p4 Q) k h e 2 a) ->
 (BQ e<=Z.of_N g<=64*p4 Q)%Z -> Train s0 gs s -> frontAt x r (p4 Y) fr w c s ->
 exists a,Obj s0 (OA (gs++dtsN K) g) a /\ frontAt x r' (p4 Q) (behindTrain fr) (w+K+2) (rN g) a.
Proof.
 intros e X R R' LY LQ Kb C Six Up G Pre H. pose proof (big_price Y LY) as BY. pose proof (big_price Q LQ) as BQ1.
 assert (Tr:exists a,Train s (dtsN K) a /\ margin r (p4 Y) (fK (settled fr)) (headDigit fr x) e 2 a).
 { destruct fr;cbn [settled fK headDigit lag] in *.
   - destruct C as [->|[C _]];[|discriminate C]. exact (free_train r Y KE x _ 2 s K R LY ltac:(discriminate) ltac:(lia) (or_introl eq_refl) H).
   - exact (free_train r Y K1 (1-x) _ c s K R LY ltac:(discriminate) ltac:(lia) ltac:(tauto) H).
   - destruct C as [->|[C _]];[|discriminate C]. pose proof (proj2 (lin3e707_train.six_bound (K-1) Y ltac:(lia))) as U.
     destruct (turn_any r (p4 Y) x _ 2 s (sixGap (K-1)) R BY (or_introl eq_refl) H (conj (Six eq_refl) U)) as (u & V & M).
     unfold sixGap in M,V. rewrite lin3e111_int.six_res in M.
     destruct (six_train r Y KE x (K-1) R LY ltac:(discriminate) ltac:(lia) _ u M) as (a & E & A).
     exists a. split;[replace K with (S (K-1)) at 1 by lia;exact (train_cons _ _ _ _ _ V E)|].
     replace e with (2-x+w+(K-1)) by (unfold e;lia). exact A. }
 destruct Tr as (a & E & A). apply Up in A.
 destruct (read_to r' (p4 Q) _ _ e 2 a Long g (fK (behindTrain fr)) (headDigit (behindTrain fr) x) (lag (behindTrain fr) x+(w+K+2)) (rN g) R' BQ1 ltac:(lia) A G
   ltac:(unfold e;destruct fr,x as [|[|x']];try lia;cbn [settled fK headDigit lag behindTrain];unfold after,lin3e714_read.headOf,lin3e714_read.sizeOf,lin3e714_read.restOf;
     cbn [reads kind turn more flipH Nat.sub Nat.eqb Nat.ltb Nat.leb orb];do 3 f_equal;lia)) as (d & V & M).
 exists d. exact (conj (obj_long _ _ _ _ _ (train_app _ _ _ _ _ Pre E) V) M).
Qed.
(* A block of markers that ends in residue two, a train and its payment: one cell for each marker and two for the end, from any front. *)
Theorem block_unit fr x P Q V w gs K g s : let n:=length gs+K in
 x<=1 -> 128<=P -> 128<=Q -> 1<=K<=S P -> gs<>[] -> Forall (fun g=>(V<=Z.of_N g<=64*p4 P)%Z) gs -> (forall d,endRes d gs=2) ->
 (BQ (lag (settled fr) x+w+n)<=V)%Z -> (V<=Z.of_N g<=64*p4 Q)%Z ->
 (forall k h a,let e:=lag (settled fr) x+w+n in sized P k h e 2 a -> sized Q k h e 2 a) -> standsAt x P fr w s ->
 exists a,Obj s (OA (gs++dtsN K) g) a /\ frontAt x (Z.of_nat Q) (p4 Q) (behindTrain fr) (w+n+2) (rN g) a.
Proof.
 cbv zeta. intros X L LQ Kb N Fit End C G Up H. rewrite !Nat.add_assoc in *.
 destruct (block_read fr (Z.of_nat P) x (p4 P) V w gs s X ltac:(lia) (big_price P L) N Fit (lin3e123_tg.BQ_up (lag (settled fr) x+w+length gs) _ _ C ltac:(lia)) H) as (b & u & U & M). rewrite End in M.
 destruct (train_read (settled fr) (Z.of_nat P) (Z.of_nat Q) x P Q (w+length gs) 2 K g s gs u X ltac:(lia) ltac:(lia) L LQ Kb (or_introl eq_refl)
   ltac:(destruct fr;discriminate) ltac:(rewrite settled_twice,Nat.add_assoc;exact Up) ltac:(rewrite settled_twice,Nat.add_assoc;split;[exact (Z.le_trans _ _ _ C (proj1 G))|exact (proj2 G)]) U M) as (a & E & A).
 exists a. split;[exact E|destruct fr;exact A].
Qed.
Lemma six_ranged P : 128<=P -> ranged P (sixGap P).
Proof.
 intro L. unfold ranged. pose proof (proj2 (lin3e707_train.six_bound P P ltac:(lia))). pose proof (big_price P L). pose proof (lin3e35_hcr.pow4_L P) as E.
 rewrite <-p4_eq,lin3e93_sweep.fourS in E. unfold sixGap in *. lia.
Qed.
(* A unit of a level P: saved markers gs, the marker of a six-gap, a full train and its payment g. A front FV first comes back to FE,
   and the payment is read at the larger size Q. *)
Theorem saved_unit fr x P Q w gs0 g s : let gs:=gs0++[sixGap P] in
 x<=1 -> 128<=P<Q -> Q+P/8<=w+length gs+P -> w+length gs+P+1<=limit P -> Forall (ranged P) gs0 -> (p4 P<=Z.of_N g<=64*p4 Q)%Z -> standsAt x P fr w s ->
 exists a,Obj s (OA (gs++dtsN P) g) a /\ frontAt x (Z.of_nat Q) (p4 Q) (behindTrain fr) (w+(length gs+P)+2) (rN g) a.
Proof.
 intros gs X (L & LQ) Lo Hi Rg G H.
 assert (Le:lag (settled fr) x+w+(length gs+P)<=limit P) by (destruct fr;cbn [settled lag];lia).
 refine (block_unit fr x P Q (p4 P) w gs P g s X L ltac:(lia) ltac:(lia) _ _ _ (small_cost P _ L Le) G _ H).
 - unfold gs. destruct gs0;discriminate.
 - apply Forall_app. exact (conj Rg (Forall_cons _ (six_ranged P L) (Forall_nil _))).
 - intro d. unfold gs. rewrite endRes_snoc. exact (lin3e111_int.six_res P).
 - intros k h a e A. exact (next_size P Q k h e 2 a (conj L LQ) ltac:(unfold e;lia) A).
Qed.
End lin3f23_read.

Module lin3v23_word.
(* The older word of a level P has size 2P+3. A register reads it from any front: FE asks nothing of its last digit b, F1 and FV want 1 or 3,
   and F1 takes 5 for "1 or 3". The digit only decides the width on FV. The gap behind the word first pays the cells that the contact takes.
   The debit depends only on the length of the train that the contact leaves, and it has the same residue for every row. *)
Import lin3b1_jump lin3e131_frzt1 lin3e20_zone lin3e714_reserve lin3e39_sz lin3e723_intro lin3e723_word lin3e722_gap lin3e724_save lin3e707_cost
 lin3e734_hold lin3e51_wakef lin3e93_sweep lin3e714_train lin3e105_skel lin3e111_marg lin3e35_hcr lin3e123_tg lin3e126_read lin3e216_room
 lin3v04_frozen lin3f27_link.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 BQ.
Definition debit t p : N := (8*lin3b1_jump.LpN (train_size t p)+1-3*N.of_nat p)%N.
(* the gap g pays the debit, the rest pays the reading at the level above and has residue c *)
Definition paid t P g c := let p:=2*P+3 in
 charge p (train_size t p) (debit t p) g /\ (p4 p<=Z.of_N (g-debit t p)<=64*p4 (Pnx P))%Z /\ rN (g-debit t p)=c.
Definition rowOf fr b := match fr,b with FE,_=>FromE | F1,_=>FromOdd | FV,1=>FromV1 | FV,_=>FromV3 end.
Definition behindWord fr := match fr with F1=>FV | _=>F1 end.
Definition wordGrowth fr b P := 2*P+match fr,b with F1,_ | FV,1=>5 | _,_=>6 end.
Theorem older_word fr x r r' P A w b s g c :
 x<=1 -> (1<=r)%Z -> (1<=r')%Z -> 128<=P -> 2*P+4<=A -> lag fr x+w<=limit P -> fr=FE \/ b=1 \/ b=3 \/ fr=F1 /\ b=5 ->
 paid (rowOf fr b) P g c ->
 (forall k h e a,w+2*P+3<=e<=w+2*P+4 -> margin r (p4 A) k h e 2 a -> margin r' (p4 (Pnx P)) k h e 2 a) ->
 frontAt x r (p4 A) fr w b s ->
 exists a,BRead s P g a /\ frontAt x r' (p4 (Pnx P)) (behindWord fr) (w+wordGrowth fr b P) c a.
Proof.
 intros X R R' L Aq U Db (G & Gp & <-) Up H. set (t:=rowOf fr b) in *. set (h:=headDigit fr x). set (q:=lag fr x+w) in *. set (p:=2*P+3) in *.
 assert (Row:fr=FE /\ t=FromE \/ fr=F1 /\ t=FromOdd \/ fr=FV /\ (b=1 /\ t=FromV1 \/ b=3 /\ t=FromV3)).
 { unfold t. destruct fr;[left;auto|right;left;auto|]. do 2 right. split;[reflexivity|]. destruct Db as [D|[->|[->|[D _]]]];try discriminate D;auto. }
 assert (Ne:t<>FromEven) by (intro D;rewrite D in Row;clear - Row;intuition discriminate).
 assert (C:forall d,bokP b d -> accepts t d).
 { intros d D. unfold bokP in D. destruct Row as [(_ & ->)|[(-> & ->)|(_ & [(-> & ->)|(-> & ->)])]];cbn [accepts];[exact I| | |];try lia.
   destruct Db as [Z0|[->|[->|[_ ->]]]];[discriminate Z0| | |];lia. }
 assert (Hh:h<=1) by (unfold h;destruct fr;cbn [headDigit];lia).
 assert (Wd:lag fr x<=2 /\ w+2*P+3<=nextQ t h q+train_size t p<=w+2*P+4).
 { unfold q,h,p. destruct Row as [(-> & ->)|[(-> & ->)|(-> & [(_ & ->)|(_ & ->)])]];cbn [lag headDigit nextQ train_size];lia. }
 set (u:=train_size t p) in *. set (e:=nextQ t h q+u) in *.
 assert (Us:2*P+2<=u<=p) by (unfold u,p;clear;destruct t;cbn [train_size];lia).
 assert (Qn:q-1<=nextQ t h q<=q+1) by (clear - Hh;destruct t;cbn [nextQ];lia).
 assert (W:e<=limit p) by (clear - U Wd;destruct Wd as (_ & Wd);unfold q,p,limit in *;rewrite !Nat.pow_2_r in *;clearbody e;nia).
 assert (U1:q+1<=limit (2*P+1)).
 { rewrite Nat.add_1_r. apply (Nat.le_lt_trans _ _ _ U). unfold limit. apply Nat.pow_lt_mono_l;lia. }
 pose proof (small_cost (2*P+1) q ltac:(lia) ltac:(unfold limit in U1;lia)) as C0.
 pose proof (small_cost (2*P+1) (nextQ t h q) ltac:(lia) ltac:(unfold limit in U1;lia)) as C1.
 pose proof (small_cost p e ltac:(unfold p;lia) W) as C2.
 (* the trains cost more than the register and less than the level above *)
 assert (Six:forall j,2*P+1<=j -> (p4 (2*P+1)<=Z.of_N (6*lin3b1_jump.LpN j))%Z).
 { intros j J. pose proof (pow4_L j) as E. rewrite <-p4_eq,fourS in E.
   pose proof (compare_p4 _ _ J). pose proof (big_price (2*P+1) ltac:(lia)). lia. }
 pose proof (Six u ltac:(lia)) as S1. pose proof (Six (u-1) ltac:(lia)) as S2.
 assert (Sc:(Z.of_N (6*LpN u)+40<=32*p4 A)%Z).
 { pose proof (pow4_L u) as E. rewrite <-p4_eq,fourS in E. pose proof (compare_p4 u p ltac:(lia)).
   pose proof (compare_p4 (S p) A ltac:(unfold p;lia)) as Top. rewrite fourS in Top. pose proof (big_price A ltac:(lia)). lia. }
 assert (Fee:(mkGc (kind (contact t)) (nextB t) (nextQ t h q)<=Z.of_N (6*lin3b1_jump.LpN (u-1)))%Z).
 { clear Gp Up H C G Row Wd Db. destruct t;cbn [contact kind nextB mkGc] in *;lia. }
 destruct (read_frozen r r' A (p4 (Pnx P)) t h q b p s g (debit t p) R R' ltac:(lia) (big_price (Pnx P) ltac:(unfold Pnx;lia))
   ltac:(fold u;unfold p in *;lia) ltac:(fold u;lia) Sc Fee G ltac:(fold u e;lia) C (fun k j a=>Up k j e a (proj2 Wd)) ltac:(unfold h,q;clear - H Row;destruct Row as [(-> & ->)|[(-> & ->)|(-> & [(_ & ->)|(_ & ->)])]];exact H)) as (a & V & Out).
 exists a. split;[exact V|]. unfold frontAt.
 replace (lag (behindWord fr) x+(w+wordGrowth fr b P)) with (leaveQ t h q p)
   by (unfold leaveQ,q,h,p,wordGrowth;clear - X Row;destruct Row as [(-> & ->)|[(-> & ->)|(-> & [(-> & ->)|(-> & ->)])]];cbn [behindWord lag headDigit nextQ train_size];lia).
 replace (fK (behindWord fr)) with (leaveK t) by (clear - Row;destruct Row as [(-> & ->)|[(-> & ->)|(-> & [(_ & ->)|(_ & ->)])]];reflexivity).
 replace (headDigit (behindWord fr) x) with (nextH t h) by (unfold h;clear - X Row;destruct Row as [(-> & ->)|[(-> & ->)|(-> & [(_ & ->)|(_ & ->)])]];cbn [behindWord headDigit nextH];lia).
 exact Out.
Qed.
(* One price serves every front: two debits differ by nothing or by 8·4^p. *)
Lemma price_paid t P g : 128<=P -> ChSz P -> priceB P g -> t<>FromEven -> paid t P g (residueB P g).
Proof.
 intros L Ch Pb Ne. destruct (word_charges P) as (E & F & _). pose proof (paid_space P L) as S. rewrite p4_eq in S. unfold priceB in Pb.
 pose proof (four_pos (2*P+3)) as Pp.
 assert (D:(Z.of_N (debit t (2*P+3))=Z.of_N (frozenCost P) \/ Z.of_N (debit t (2*P+3))=Z.of_N (frozenCost P)+8*p4 (2*P+3))%Z).
 { rewrite <-F. destruct t;[right|right|contradiction|left|right|right];reflexivity. }
 assert (Le:(debit t (2*P+3)<=g)%N) by lia.
 split;[|split;[lia|]].
 - apply charge_width;[exact (child_length _ Ch)| | |destruct t;cbn [train_size];lia|exact Le];destruct t;cbn [train_size];lia.
 - unfold residueB,rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod. change (Z.of_N 4) with 4%Z. lia.
Qed.
Lemma ceiling_limit k : lin3e707_train.ceiling k<=limit (lin3e35_kap.PK k).
Proof. apply Nat.pow_le_mono_l. unfold lin3e35_kap.PK. lia. Qed.
End lin3v23_word.

Module lin3i13_top.
(* At the tenth visit the lower row carries the new arrival u. *)
Import List lin3e20_zone lin3e41_tow lin3e42_fast lin3e626_kind.
Definition contact P w u : Prop := let C:=Pnx P in
 exists gs yy g,w=(gs++[lin3e525_tick.sixGap P],Some yy,Some g)::lin3e572_start.singleton C u /\
 length gs=5 /\ Forall (lin3e715_saved.taggedGap P) gs /\ lin3e737_ramp.smallFee P yy /\
 lin3e723_intro.priceB P g /\ RegA P /\ lin3e723_intro.residueB P g=3 /\
 lin3e739_pay.looseBand C (Z.to_N (u-lin3e227_upper.tollL C)).
Definition holdAt P w := exists u,contact P w u.

Import lin3e725_tag lin3e734_prices lin3e583_lift lin3e570_lift lin3e570_slots lin3e570_row lin3e583_pass.
(* The payment at date three buys a four-step call and three quiet
   visits. At date ten the ledger, both fees and the child are fixed. *)
Theorem contact_plan d r p v z :
 let P:=dP d in let C:=Pnx P in
 RegA P -> plainRow d r -> 20<=p -> p+6<=S C ->
 about (p+S C+1) v -> lastPrices d r -> emptySlots d r 3 (N.of_nat v) z [] ->
 exists w,climbs P (rowIn d r) 3 7 z w /\ holdAt P w.
Proof.
 intros P C R A L H Pay [F Last] E.
 destruct Pay as [V1 V2]. rewrite Nat.add_1_r,lin3e93_sweep.fourS in V1,V2. pose proof (lin3e93_sweep.four_pos (p+S C)) as P0.
 pose proof (lin3e216_room.compare_p4 (3+S C) (p+S C) ltac:(lia)) as V3. rewrite lin3e93_sweep.p4plus in V3. change (lin3e93_sweep.p4 3) with 64%Z in V3.
 destruct (lin3e583_nine.gate d r 3 v R F ltac:(fold P C;clear - V1 V3 P0;lia)) as (Gate & Seed). fold P C in Seed.
 set (u:=sentAt d r 3 (N.of_nat v)) in *.
 pose proof (lin3e572_nine.new_rise P u (Z.le_trans _ _ _ (Z.lt_le_incl _ _ (lin3e93_sweep.four_pos _)) (proj1 (proj1 Seed)))) as Rise.
 destruct (lin3e583_lift.route_four d r 3 _ z [] _ R eq_refl Gate E Rise)
   as (s & Call & (P7 & V7 & T7)).
 destruct (row_three d r 7 _ s Last P7 V7) as (w & Rest & P10 & T10 & V10).
 pose proof (row_view d r 10 w _ _ _ P10 V10) as View. rewrite T10,T7 in View.
 exists w. split;[exact (climbs_join _ _ 3 4 3 _ _ _ Call Rest)|].
 pose proof (lin3e288_class.max_width d (proj1 (proj1 A))) as M.
 assert (Prices:paidWindow d r 3).
 { apply paid_window;[exact A|exact M|]. intros i I.
   destruct (lt_dec i 7);[apply (proj1 F)|apply Last];lia. }
 pose proof (proj1 (proj2 A)) as M4.
 destruct (from_previous d r 3 R M4 Prices) as ((FA & FR) & Pb & Rb).
 destruct (lin3e722_place.train_band P _ _ R M4 (Prices 8 ltac:(lia)) (Prices 9 ltac:(lia))) as (_ & _ & _ & SC).
 destruct (lin3e735_train.original_prices d r 10 A ltac:(lia)
    (Z.le_trans _ _ _ (proj2 (lin3e570_block.price_bounds _ _ _ (Last 9 ltac:(lia)))) (lin3e735_read.marker_room d R M))) as [Len Gs].
 exists u. do 3 eexists. split;[exact View|]. split;[exact Len|]. split;[exact Gs|].
 split;[exact (conj (conj (proj1 FA) SC) FR)|]. split;[exact Pb|]. split;[exact R|].
 split;[exact Rb|]. unfold lin3e739_pay.looseBand.
 pose proof (lin3e216_room.compare_p4 (7+(p+S C)) (PEof C) ltac:(unfold PEof;lia)) as V4. rewrite lin3e93_sweep.p4plus in V4. change (lin3e93_sweep.p4 7) with 16384%Z in V4.
 unfold lin3e583_nine.seeds in Seed. fold C. clear - Seed V2 V4 P0. lia.
Qed.

Import lin3e614_save lin3e619_place lin3e614_seed lin3ex6u_c_h50_bridge.
(* The merge and placement set up the first price pair. Its exit
   uses the same test as a four-visit block farther along the row. *)
Lemma pair_plan d W r U u :
 let P:=dP d in let g:=rowIn d r in
 lin3x17_row.rowPrefix d W r U -> 2<=U -> largeEntry P u ->
 climbs P g 0 2 (lin3e572_start.singleton P u) (readyPair P (g 0) (g 1) u) /\
 lin3e526_stop.shortPath d (pairRow P (g 0) (g 1) u) (g 2) /\ [g 1]=rowList d r 2.
Proof.
 intros P g R Bound Entry. pose proof (proj1 (proj2 R)) as Reg.
 pose proof (rect_lone _ _ _ _ R) as Lone.
 destruct (lin3e413_seed.first_merge d (g 0) u Reg Lone (proj1 Entry)) as [Seed Gap]. fold P in Gap.
 set (h:=lin3e230_cost.thirdGap _ _) in Gap.
 assert (Half:(4*Z.of_nat (S (Pnx P))<=h /\ 2*h<lin3e93_sweep.p4 (S (Pnx P)))%Z).
 { rewrite lin3e93_sweep.fourS. pose proof (proj2 Entry) as Up. clear - Gap Up. lia. }
 destruct (arm_pair d (g 0) (g 1) u Seed Lone (rect_fund _ _ _ _ R 1 ltac:(lia)))
   as (First & Second & Big).
 split.
 - exists (merged P (g 0) u). split;[exact First|]. exists (readyPair P (g 0) (g 1) u). exact (conj Second eq_refl).
 - pose proof (proj1 (proj2 (proj1 R))) as L.
   pose proof (lin3e530_ledger.first_tagged _ (lin3e41_tow.dkap d) r L 0) as X.
   pose proof (lin3e530_ledger.first_tagged _ (lin3e41_tow.dkap d) r L 1) as Y.
   change (rowPrice d r 0=g 0) in X. change (rowPrice d r 1=g 1) in Y.
   assert (List:[g 1]=rowList d r 2) by (rewrite <-Y;reflexivity).
   split;[|exact List].
   pose proof (rect_fund _ _ _ _ R 2 Bound) as Scan.
   pose proof (price_position d r 2 L) as Price. unfold rowFund in Scan. rewrite <-List in Scan,Price.
   destruct (rect_pair _ _ _ _ R 0 Bound) as [Route Hit]. rewrite X,Y in Route,Hit.
   exact (lin3e583_four.short_row d (g 2) [g 1] (rowPrice d r 2) _ _
     Scan Price Big Route Hit Half).
Qed.
(* Every contact consists of two visits to prepare the pair, one
   request, and seven visits paid for by the returning amount. *)
Theorem ten_plan d W r U u :
 let P:=dP d in let g:=rowIn d r in let q:=S (Pnx P) in let v:=readyPair P (g 0) (g 1) u in
 lin3x17_row.rowPrefix d W r U -> 9<=U -> plainRow d r -> largeEntry P u ->
 exists next,climbs P g 0 2 (lin3e572_start.singleton P u) v /\
   lin3e529_install.exits P (g 2) v (lin3e529_install.turnStop q) next /\
   forall p a,20<=p -> p+6<=q -> about (p+q+1) a ->
   exists w,climbs P g 3 7 (next a) w /\ holdAt P w.
Proof.
 intros P g q v R HU Plain Entry.
 pose proof (proj1 (proj2 R)) as Reg.
 destruct (pair_plan d W r U u R ltac:(lia) Entry) as (Plan & Short & List).
 eexists. split;[exact Plan|]. split;[exact (lin3e582_cap.short_exit d _ _ Reg Short)|].
 intros p a L H Pay. apply (contact_plan d r p a _ Reg Plain L H Pay (rect_last _ _ _ _ R HU)).
 destruct Pay as [Y _]. rewrite Nat.add_1_r,lin3e93_sweep.fourS in Y. pose proof (lin3e93_sweep.four_pos (p+q)).
 replace (N.of_nat a) with (N.of_nat (a+2)-2)%N by lia.
 apply (lin3e583_four.short_slots d r 2 (pairRow P (g 0) (g 1) u) (N.of_nat (a+2)) (p+q) Reg eq_refl List Short).
 - unfold q,Pnx. fold P. lia.
 - rewrite nat_N_Z. lia.
Qed.
End lin3i13_top.

Module lin3i09_fee.
Import lin3e729_caller lin3e565_seed lin3e565_tail lin3e566_stream lin3e570_quiet.
Lemma third_len j a : a<4 -> thirdLength (thirdDate j+a)=j.
Proof.
 intro A. unfold thirdLength,thirdDate. replace (5+4*S j+a-9) with (a+j*4) by lia.
 rewrite Nat.div_add by lia. rewrite (Nat.div_small a 4 A). reflexivity.
Qed.
Local Transparent returnFields.
(* The slot of a row s dates after the call at thirdDate j, for s<=3. *)
Definition phase d r j s : lin3e257_budget.slot := advanceFields d r (thirdDate j) s (rowGap d r j,None,None).
Theorem fields_at d r j s : s<=3 -> returnFields d r (thirdDate j+s)=phase d r j s.
Proof.
 intro S3. unfold returnFields,phase. cbv zeta. rewrite (third_len j s ltac:(lia)).
 replace (thirdDate j+s-thirdDate j) with s by lia. reflexivity.
Qed.
Lemma phase_at d r u : 9<=u -> lin3e257_budget.phaseR (returnFields d r u)=u-thirdDate (thirdLength u).
Proof. intro U. pose proof (third_tail u U). unfold returnFields. cbv zeta. rewrite phase_inc;cbn [lin3e257_budget.phaseR];lia. Qed.
End lin3i09_fee.
