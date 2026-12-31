(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3e105_skel lin3e131_frzt1 lin3e93_sweep lin3r_round lin3r_rules lin3e707_cost.
From L3 Require Import d18_to_d26_hand e107_to_e472_return e111_conv_to_int e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e17_to_e54_endl
 e331_to_e709_stage e112_to_e216_room e136_to_e608_balance e210_to_e690_price e93_to_e191_boundary e37_to_e127_toti e52_to_e52_e2 r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e714_train.
Import lin3e136_gap lin3e111_marg lin3e107_cfold List lin3e105_skel lin3e111_int lin3e123_tg lin3e17_val lin3e707_train lin3e714_reserve
 lin3e714_read lin3e714_step lin3e93_sweep lin3e126_read lin3f79_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ranged P g := (p4 P<=Z.of_N g<=64*p4 P)%Z.
Definition limit P := (4*P+16)^2.
Lemma big_price P : 128<=P -> (256<=p4 P)%Z.
Proof.
 intro L. rewrite p4_eq. change 256%Z with (4^4)%Z. apply Z.pow_le_mono_r;lia.
Qed.
(* gaps of residue 2 cost at most 4 after a gap of residue 2 *)
Lemma pays_two j gs : j<>KV -> Forall (fun g=>(4<=Z.of_N g)%Z /\ rN g=2) gs -> forall q,pays j 2 q gs /\ endRes 2 gs=2.
Proof.
 intros J F. induction F as [|g gs (G & E) F IH];intro q;[split;[exact I|reflexivity]|].
 cbn [pays endRes]. rewrite E. destruct (IH (S q)) as (A & B). split;[split;[|exact A]|exact B].
 unfold mkGc. destruct j;[lia|exact G|contradiction].
Qed.
Lemma six_fit p P : p<=S P -> Forall (fun g=>(4<=Z.of_N g<=64*p4 P)%Z /\ rN g=2) (dtsN p) /\ length (dtsN p)=p.
Proof.
 induction p as [|p IH];intro L;cbn [dtsN length];[split;[constructor|reflexivity]|].
 destruct (IH ltac:(lia)) as (A & B). split;[|now rewrite B]. constructor;[|exact A]. exact (conj (six_bound p P ltac:(lia)) (six_res p)).
Qed.
(* the first marker of a train of size p pays for any residue, if the train is long enough for the price *)
Lemma first_fee k b q p : k<>KV -> 1<=p -> (BQ q<=2*p4 p-2)%Z -> (mkGc k b q<=Z.of_N (6*lin3b1_jump.LpN (p-1)))%Z.
Proof.
 intros K P C. rewrite room_Z. pose proof (p4_Lp (p-1)) as T. replace (S (p-1)) with p in T by lia. pose proof (BQ_ge q).
 assert (B:(mkGc k b q<=BQ q)%Z) by (unfold mkGc;destruct k,b as [|[|[|[|[|b]]]]];try contradiction;lia). lia.
Qed.
(* a whole train, for any residue c the first marker can pay *)
Lemma unit_low r P j h q c s p : (1<=r)%Z -> (256<=p4 P)%Z -> j<>KV -> 1<=p<=S (S P) -> (mkGc j c q<=Z.of_N (6*lin3b1_jump.LpN (p-1)))%Z -> margin r (p4 P) j h q c s ->
 exists d,Train s (dtsN p) d /\ margin r (p4 P) j h (q+p) 2 d /\ (lower s -> lower d).
Proof.
 intros R L J K G F. destruct p as [|p];[lia|]. replace (S p-1) with p in G by lia.
 destruct (six_fit p P ltac:(lia)) as (A & B).
 destruct (pays_two j (dtsN p) J (Forall_impl _ (fun g H=>conj (proj1 (proj1 H)) (proj2 H)) A) (S q)) as (C & E).
 destruct (train_low r (p4 P) j h (dtsN (S p)) R L J) with (q:=q) (b:=c) (s:=s) as (d & T & M);try assumption.
 - constructor;[exact (proj2 (six_bound p P ltac:(lia)))|exact (Forall_impl _ (fun g H=>proj2 (proj1 H)) A)].
 - cbn [dtsN pays]. rewrite six_res. exact (conj G C).
 - exists d. split;[exact T|]. cbn [dtsN length endRes] in M. rewrite six_res,B,E in M. exact M.
Qed.
Corollary unit_train r P j h q c s p : (1<=r)%Z -> (256<=p4 P)%Z -> j<>KV -> 1<=p<=S (S P) -> (mkGc j c q<=Z.of_N (6*lin3b1_jump.LpN (p-1)))%Z -> margin r (p4 P) j h q c s ->
 exists d,Train s (dtsN p) d /\ margin r (p4 P) j h (q+p) 2 d.
Proof. intros R L J K G F. destruct (unit_low _ _ _ _ _ _ _ _ R L J K G F) as (d & T & M & _). exact (ex_intro _ d (conj T M)). Qed.
Lemma pay_train r P j h q c s p : (1<=r)%Z -> 128<=P -> j<>KV -> 1<=p<=S (S P) -> (mkGc j c q<=Z.of_N (6*lin3b1_jump.LpN (p-1)))%Z -> margin r (p4 P) j h q c s ->
 exists d,Train s (dtsN p) d /\ margin r (p4 P) j h (q+p) 2 d.
Proof. intros R L. exact (unit_train r P j h q c s p R (big_price P L)). Qed.
(* after a gap of residue 2, or a wake (class 4), the first marker costs at most 4 *)
Lemma free_train r P j h q c s p : (1<=r)%Z -> 128<=P -> j<>KV -> 1<=p<=S (S P) -> c=2 \/ c=4 -> margin r (p4 P) j h q c s ->
 exists d,Train s (dtsN p) d /\ margin r (p4 P) j h (q+p) 2 d.
Proof.
 intros R L J K C. apply pay_train;try assumption.
 pose proof (proj1 (six_bound (p-1) P ltac:(lia))). unfold mkGc. destruct C;subst c;(destruct j;[lia|assumption|contradiction]).
Qed.
Lemma six_train r P j h p : (1<=r)%Z -> 128<=P -> j<>KV -> p<=S P -> forall q s,margin r (p4 P) j h q 2 s ->
 exists d,Train s (dtsN p) d /\ margin r (p4 P) j h (q+p) 2 d.
Proof.
 intros R L J A q s H. destruct p as [|p].
 - rewrite Nat.add_0_r. exists s. exact (conj (train_nil s) H).
 - exact (free_train r P j h q 2 s (S p) R L J ltac:(lia) (or_introl eq_refl) H).
Qed.
End lin3e714_train.

Module lin3e366_drop.
Import List lin3e136_fs lin3e136_frz lin3e216_room lin3e123_tg lin3e136_ev lin3e105_skel lin3d25_train lin3e51_wake lin3e111_marg lin3e714_reserve
 lin3e714_read lin3e714_step lin3e714_train lin3r_rules lin3r_round lin3e126_read lin3e107_cfold lin3e136_gap lin3e213_train lin3e213_contact
 lin3e203_ret lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
(* A train with the word E behind it and g blanks is one step of a register with a margin. *)
Theorem train_step r P k h q b s p E g k' h' q' b' : 1<=r -> 256<=p4 P -> k<>KV -> (1<=p<=S (S P))%nat -> BQ q<=2*p4 p-2 -> margin r (p4 P) k h q b s ->
 BQ (q+p)<=Z.of_nat g<=64*p4 P -> after (k,h,(q+p)%nat,2%nat) E (N.of_nat g)=Some (k',h',q',b') ->
 exists d,lin3f79_base.StepOKL s (train E p g) (trainMass p+(length (cells E)+g)) d /\ margin r (p4 P) k' h' q' b' d /\ (lower s -> lower d).
Proof.
 intros R Big K Pp Fee M G Aft.
 destruct (unit_low r P k h q b s p R Big K Pp (first_fee k b q p K (proj1 Pp) Fee) M) as (d & T & Md & Ld).
 destruct (read_low r (p4 P) k h (q+p) 2%nat d E (N.of_nat g) _ _ _ _ R Big ltac:(clear;lia) Md ltac:(rewrite nat_N_Z;exact G) Aft) as (d2 & Rd & M2 & L2).
 exists d2. split;[|exact (conj M2 (fun L=>L2 (Ld L)))].
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ T Rd) as End.
 cbv beta in End. rewrite dts_dtsN,Nat2N.id in End. exact End.
Qed.
(* A register with the head digit 0 and a margin dies in the gap. The counter that it leaves has the size of its whole range. *)
Theorem register_dies r X k q b s B l f r0 c : 1<=r -> 256<=X -> margin r X k 1 q b s -> lower s -> 12*p4 q<=Z.of_nat f -> holding s B l ([S0]^^f *> r0) c ->
 exists y g,(p4 (S q)<=Z.of_nat y<=Z.of_nat B+8*p4 q-BQ q /\ Z.of_nat f-12*p4 q<=Z.of_nat g<=Z.of_nat f) /\
 ((b<4)%nat -> Z.of_nat y mod 4=(Z.of_nat B-Z.of_nat b+tofs k) mod 4 /\ Z.of_nat g mod 4=(Z.of_nat f+Z.of_nat b) mod 4) /\
 c -[tm]->* lin3t_round.CHr l [2%nat;y] [Tp] (openTrain (endBy k) (q-1) g r0).
Proof.
 intros R Big M L Pay (X0 & N & j & RX & Sum & ->).
 destruct (open_any r X _ _ _ _ _ R Big M) as (Hd & V & m & -> & Len & Res & Mg2 & Q2 & Bm & _).
 destruct Hd as [|x [|]];try discriminate Len. cbn in L. subst x. destruct Mg2 as (_ & Low). change (Z.of_nat 0) with 0 in Low. pose proof (BQ_ge q) as Ge.
 pose proof (p4_Lp (q-1)) as Lq. replace (S (q-1)) with q in Lq by (clear - Q2;lia).
 assert (Price:V<=exitCost q V<=12*p4 q) by (unfold exitCost;rewrite fourS;clear - Low Bm Ge Lq;lia).
 destruct (settle k q _ X0 N f Q2 RX ltac:(clear - Low Bm Ge;lia) ltac:(clear - Price Pay Low Bm Ge;lia) l j r0) as (y & Out & Bigy & Step).
 exists y,(remains q V f). split;[|split;[|exact (progress_evstep _ _ _ Step)]].
 1:{ assert (Tof:tofs k<=1) by (clear;destruct k;cbn [tofs];lia). cbn [clS] in Sum. unfold remains. rewrite (fourS q) in *. clear - Out Bigy Tof Low Bm Ge Price Sum Pay Q2. lia. }
 intro B4. assert (E:(V+Z.of_nat b) mod 4=0) by (clear - Res B4;unfold bokP,bres in Res;lia).
 unfold remains. unfold exitCost in *. rewrite (fourS q) in *. cbn [clS] in Sum. clear - E Out Sum Price Pay. lia.
Qed.
(* A register that runs over a complete train, reads the word E behind it and dies in the gap. If it has a margin and starts
   in the lower half of its range, it still is there after both, so the counter that it leaves has the size of the whole range. *)
Theorem train_death r P k h q b s p E k' a B l f r0 c : let e:=(a+(q+p))%nat in
 1<=r -> (4<=P)%nat -> k<>KV -> (2<=p<=S (S P))%nat -> BQ (q+p)<=2*p4 p-2 -> margin r (p4 P) k h q b s -> lower s ->
 (forall g,after (k,h,(q+p)%nat,2%nat) E g=Some (k',1%nat,e,lin3e105_skel.rN g)) -> power e<=Z.of_nat f ->
 holding s B l (train E p f r0) c ->
 exists y b,(p4 (S e)<=Z.of_nat y<=Z.of_nat B+9*p4 e /\ Z.of_nat f-power e<=Z.of_nat b<=Z.of_nat f) /\
 c -[tm]->* lin3t_round.CHr l [2%nat;y] [Tp] (openTrain (endBy k') (e-1) b r0).
Proof.
 intros e R P4 K Pp Fee M L Aft Pay H. set (z:=(q+p)%nat) in *. pose proof (BQ_ge z) as Ge.
 pose proof (compare_p4 4 P ltac:(lia)) as Big. change (p4 4) with 256 in Big.
 pose proof (compare_p4 p (S (S P)) ltac:(lia)) as Up. rewrite !fourS in Up.
 set (n:=Z.to_nat (BQ z)). assert (Eb:Z.of_nat n=BQ z) by lia.
 destruct (train_step r P k h q b s p E n _ _ _ _ R Big K ltac:(lia) ltac:(clear - Fee;unfold z,BQ,passesZ in *;lia) M ltac:(fold z;lia) (Aft _)) as (d2 & End & M2 & L2).
 destruct (open_any r (p4 P) _ _ _ _ _ R Big M) as (_ & _ & _ & _ & _ & _ & _ & Q2 & _).
 assert (P5:(4<=p)%nat) by (destruct (Nat.le_gt_cases 4 p) as [C|C];[exact C|pose proof (compare_p4 p 3 ltac:(clear - C;lia)) as C3;change (p4 3) with 64 in C3;clear - C3 Fee Ge;lia]).
 pose proof (compare_p4 (S p) e ltac:(unfold e,z;clear - Q2;lia)) as Cmp. rewrite fourS in Cmp. pose proof (four_pos p) as Pos.
 assert (Pw:power e=64*p4 e) by (unfold power;rewrite <-p4_eq,Nat.add_comm,p4plus;reflexivity).
 replace f with (n+(f-n))%nat in H by (clear - Pay Pw Fee Cmp Eb Pos;lia). rewrite train_zeros in H.
 destruct (pass_word _ _ _ _ _ _ ([S0]^^(f-n) *> r0) _ End H) as (c2 & P2 & H2).
 destruct (register_dies r (p4 P) k' e _ d2 _ l (f-n) r0 c2 R Big M2 (L2 L) ltac:(clear - Pay Pw Fee Cmp Eb Pos;lia) H2) as (y & g & (Y & G) & _ & Run).
 exists y,g. split;[|exact (evstep_trans _ _ _ _ P2 Run)]. split;[|clear - G Pw Fee Cmp Eb Pos;lia].
 pose proof (mass_formula p) as Mass. assert (Ge3:BQ z<=BQ e) by (unfold BQ,passesZ,e;clear;lia).
 assert (L16:(length (cells E)<=16)%nat) by (clear;destruct E;cbn;lia). pose proof (lin3e38_lvk.p4_lin e ltac:(unfold e,z;clear - P5 Q2;lia)) as Lin. rewrite <-p4_eq in Lin.
 assert (Pe:(p<=e /\ 4<=e)%nat) by (unfold e,z;clear - P5;lia). clear - Y Mass Ge3 L16 Eb Cmp Lin Pe. lia.
Qed.
(* The sibling without a head. A register that crosses a train and loses its head at the word behind it freezes in the gap.
   What it has read is given by one number V, from 1/(2r) of its range up to the lower half: the count and the gap that is left follow from V. *)
Theorem train_return r P k h q b s p E k' z B l K f R c :
 1<=r -> 256<=p4 P -> k<>KV -> (1<=p<=S (S P))%nat -> BQ q<=2*p4 p-2 -> BQ (q+p)<=64*p4 P -> margin r (p4 P) k h q b s -> lower s ->
 (forall g,after (k,h,(q+p)%nat,2%nat) E g=Some (k',0%nat,z,lin3e105_skel.rN g)) -> BQ (q+p)+3*p4 z<=Z.of_nat f ->
 holding s B (ls l K) (train E p f R) c ->
 exists V y g,(p4 z<=r*V /\ V<=2*p4 z+BQ (q+p) /\ V mod 4=0) /\ c -[tm]->+ endCfg l K y (k',[],z,V) ([S0]^^g *> R) /\
 Z.of_nat g=Z.of_nat f-endNeed (k',[],z,V) /\ Z.of_nat (S y)=Z.of_nat (B+(trainMass p+length (cells E)))+endGap (k',[],z,V).
Proof.
 intros Rp Big K1 Pp Fee Top M L Aft Room H. pose proof (BQ_ge (q+p)) as Ge.
 set (n:=Z.to_nat (BQ (q+p))). assert (En:Z.of_nat n=BQ (q+p)) by (unfold n;clear - Ge;lia).
 assert (N4:Z.of_nat n mod 4=0) by (rewrite En;unfold BQ,passesZ;clear;lia). clearbody n.
 destruct (train_step r P k h q b s p E n _ _ _ _ Rp Big K1 Pp Fee M ltac:(clear - En Top;lia) (Aft _)) as (d & T & Md & Ld).
 destruct (open_any r (p4 P) _ _ _ _ _ Rp Big Md) as (Hd & I & m & -> & Len & Res & Mg2 & Z2 & Bm & Bal).
 destruct Hd;[|discriminate Len]. specialize (Ld L). cbn [lower Mg] in Ld,Mg2. pose proof (BQ_ge z) as Gz. pose proof (four_pos z) as Pz.
 assert (Low:p4 z<=r*I).
 { unfold lin3xs6_rel.dn,lin3xs6_rel.nu,lin3e111_marg.zl in Bal. pose proof (lin3xs6_rel.keep_nn k' (p4 P) ltac:(clear - Big;lia)) as Kn.
   assert (mI:m<=I) by (clear - Mg2 Pz;lia). clear - Bal Kn Rp Pz mI. nia. }
 assert (I4:I mod 4=0) by (unfold lin3e105_skel.rN,bokP,bres in Res;clear - Res N4;lia).
 pose proof (cwx_ub z) as Cw.
 assert (Z5:(5<=z)%nat) by (destruct (Nat.le_gt_cases z 4) as [C|C];[pose proof (compare_p4 z 4 C) as C4;change (p4 4) with 256 in C4;clear - C4 Mg2 Bm Gz|clear - C];lia).
 pose proof (lin3e38_lvk.p4_lin z Z5) as Lin. rewrite <-p4_eq in Lin.
 replace f with (n+(f-n))%nat in H by (clear - En Room Pz;lia). rewrite train_zeros in H.
 destruct (pass_word _ _ _ _ _ _ ([S0]^^(f-n) *> R) _ T H) as (c1 & R1 & (Y & N & t & RX & Sum & ->)).
 assert (Need:endNeed (k',[],z,I)<=Z.of_nat (f-n)) by (cbn [endNeed];clear - Ld Cw Lin Room En Z5;lia).
 destruct (gap_end (k',[],z,I) Y N (f-n) ltac:(split;[exact Z2|clear - Mg2 Bm Gz Pz;lia]) RX Need l K t R) as (y & End & Count).
 exists (I+Z.of_nat n),y. eexists. split;[|split;[exact (evstep_progress_trans _ _ _ _ R1 End)|]].
 - split;[clear - Low Rp;nia|]. split;[clear - Ld En;lia|clear - I4 N4;lia].
 - cbn [endNeed endGap clS] in *. unfold freeze_count in *. split;[clear - Need En Room Pz;lia|destruct (isV k');clear - Count Sum;lia].
Qed.
End lin3e366_drop.

Module lin3v04_frozen.
(* A frozen word is read in three steps: the contact, a row t of the table lin3e131_frzt1, the train that it leaves, and the gap behind.
   The row gives everything: kind, head digit and size at the exit. The residue at the entry has to be one that the row accepts, and that at the exit is the one of the gap. *)
Import lin3e51_wakef lin3e105_skel lin3e111_marg lin3e123_tg lin3e126_read lin3e131_frzt1 lin3e714_reserve lin3e714_step lin3e714_train lin3e734_hold
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 BQ.
Definition leaveK t := match t with FromOdd => KV | _ => K1 end.
Definition leaveQ t h q p := nextQ t h q+train_size t p+match t with FromOdd => 3 | _ => 2 end.
(* The reserve may be raised, and the scale changed, before the gap is read (Up). *)
Theorem read_frozen r r' P Y t h q b p s g n : let u:=train_size t p in let w:=nextQ t h q+u in
 (1<=r)%Z -> (1<=r')%Z -> 128<=P -> (256<=Y)%Z -> 1<=u<=S P ->
 (BQ q<=Z.of_N (6*lin3b1_jump.LpN u))%Z -> (Z.of_N (6*lin3b1_jump.LpN u)+40<=32*p4 P)%Z ->
 (mkGc (kind (contact t)) (nextB t) (nextQ t h q)<=Z.of_N (6*lin3b1_jump.LpN (u-1)))%Z ->
 charge p u n g -> (BQ w<=Z.of_N (g-n)<=64*Y)%Z -> (forall d,bokP b d -> accepts t d) ->
 (forall k j a,margin r (p4 P) k j w 2 a -> margin r' Y k j w 2 a) ->
 margin r (p4 P) (sourceK t) h q b s ->
 exists a,reads_word s p g a /\ margin r' Y (leaveK t) (nextH t h) (leaveQ t h q p) (rN (g-n)) a.
Proof.
 intros u w R R' L Y0 U Rm Sc Fee G Gp C Up H.
 destruct (frozen_any r _ t h q b p s g n R (big_price P L) H Rm ltac:(fold u;destruct (isV (sourceK t));lia) G C) as (a & E & M).
 destruct (pay_train r P (kind (contact t)) (nextH t h) (nextQ t h q) (nextB t) a u R L ltac:(destruct t;discriminate) ltac:(clear - U;lia) Fee M) as (d & V & Last).
 destruct (read_to r' Y (kind (contact t)) (nextH t h) w 2 d Short (g-n)%N (leaveK t) (nextH t h) (leaveQ t h q p) (rN (g-n)) R' Y0
   ltac:(lia) (Up _ _ _ Last) Gp ltac:(unfold leaveQ;fold u w;rewrite (Nat.add_comm w);destruct t;reflexivity)) as (y & O & End).
 exists y. exact (conj (finish_contact _ _ _ _ _ _ _ _ E V O) End).
Qed.
End lin3v04_frozen.

Module lin3e737_ramp.
Import lin3e105_skel lin3e93_sweep.
Local Opaque p4.
Definition halfP P := 2*P+6.
Definition smallFee P g :=
 (p4 P<=Z.of_N g<=p4 (halfP P))%Z /\ rN g=1.
End lin3e737_ramp.


Module lin3e478_gen.
Import lin3e478_ratio.
Local Open Scope Z_scope.
(* The next count. The price comparison determines a step of four or five. *)
Fixpoint final_count c x (a n:nat) : nat :=
 match n with
 | O => a
 | S k => let m:=final_count c x a k in (m+stride c (x+8*Z.of_nat k) m)%nat
 end.
Lemma count_step c x a k :
 let m:=final_count c x a k in (m+4<=final_count c x a (S k)<=m+5)%nat.
Proof.
 cbn [final_count]. unfold stride. destruct (_ <? _); lia.
Qed.
End lin3e478_gen.
