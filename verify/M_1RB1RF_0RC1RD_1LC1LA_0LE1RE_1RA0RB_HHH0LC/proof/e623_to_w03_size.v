(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e494_to_h10_route d0_to_e18_cycle e137_to_e293_walk e206_to_e618_low e210_to_e690_price e221_to_e308_gate
 e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e306_to_e534_residue e311_to_e525_entry e38_to_e239_charge e39_to_w48_pow
 e415_to_e415_join e445_to_i49_final e478_to_e478_gen e540_to_e559_prefix e556_to_i44_tape e573_to_e601_four e602_to_zl4_start e74_to_e96_ind
 e84_to_e734_frozen e89_to_e493_accept.
From L3 Require lin3e221_loop lin3e233_train lin3e35_kap lin3e476_step lin3e93_sweep lin3r_rules.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3zh0_arrive.
(* The parent and its contact are consecutive rows at every depth. *)
Import lin3h05_origin lin3e223_place lin3e401_scale lin3e540_entry lin3e20_zone lin3e476_step lin3e93_sweep lin3e221_loop lin3e636_base lin3i25_sizes
 lin3e366_train.
Local Opaque lin3e35_kap.P0K freeAtO p4.
Lemma first_gap k : let C:=Pnx (upperP k) in
 C=firstHeight k+3*lin3e35_kap.P0K k+5 /\ 32*lin3e35_kap.P0K k+72<=C.
Proof.
 intro C. pose proof (lin3e514_deficit.exponent_distance k) as D.
 assert (E:jump_at k=sizeD (lin3e230_fire.third k) (firstHeight k-2)) by reflexivity.
 pose proof (lin3e373_cost.scales_jump k) as [S0 _]. change (10<=firstHeight k-2) in S0.
 rewrite E in D. unfold lin3e514_deficit.upstairs,sizeD,lin3e233_train.z3,lin3e230_fire.third,PEof in D. fold C in D.
 split;[lia|unfold C,upperP,lin3e35_kap.PK,Pnx;lia].
Qed.
(* The heights at the contact of the row M: before the walk over it and
   after. The row has the size PL k (2+M). *)
Definition lower k M := farE k (firstHeight k) M.
Definition altitude k M := farX k (firstHeight k) M.
Lemma heights k M : let P:=lin3e35_kap.P0K k in let W:=lin3e38_lvl.PL k (2+M) in
 32*P+72<=W /\ lower k M+3*P+5=W+M /\ altitude k M+3*P+1=2*W+M.
Proof.
 intros P W. destruct (first_gap k) as [E L]. pose proof (row_floor k M).
 destruct (farE_balance k (firstHeight k) M ltac:(lia)) as (_ & T & X & _).
 unfold lower,altitude,P,W. lia.
Qed.
(* The start of level n+4 on a suffix of size v; the size lies between two
   heights of the level. n rows stand above the root, and the last of them
   makes the contact; the root itself makes it when n=0. The gap pays for
   every visit up to the contact. The suffix and the register in front of
   it together have the size s=v+e. *)
Definition entrance n v src := let k:=level n in let h:=lower k n in let e:=altitude k n in
 h+17<=v /\ v+7<=e /\ exists j gd,(Z.of_nat gd<=p4 (e-3))%Z /\
 lin3e358_entry.room_after n gd (3*p4 (h+3))%Z /\ src=lin3e96_ind.DthAt (S n) false gd (right_at j v).
(* The first height e of a level stands between three and six P0K below the contact row of the parent. *)
Lemma height_room n e : let k:=level n in let C:=Pnx (upperP k) in let P:=lin3e35_kap.P0K k in
 e+3*P+5<=C<=e+6*P+10 -> 20<=e /\ e+n+8<=C /\ C+10<=2*e.
Proof.
 intros k C P H. pose proof (proj2 (first_gap k)) as Big. fold C P in Big. pose proof (lin3e92_crossz.lK_lin k).
 assert (k<=P) by (change (k<=N.to_nat (23*lin3e35_kap.lK k+4));lia). unfold k,level in *. lia.
Qed.
Lemma sizes n v : let k:=level n in let C:=Pnx (upperP k) in let W:=lin3e38_lvl.PL k (2+n) in
 let h:=lower k n in let e:=altitude k n in h+17<=v -> v+7<=e ->
 (20<=firstHeight k /\ firstHeight k+n+8<=C /\ C+10<=2*firstHeight k) /\ firstHeight k<=h /\ 84<=v /\ far_scale e v /\ 2*W+7<=v+e /\ v+e+7<=Pnx W.
Proof.
 intros k C W h e Low High. assert (K:k=n+4) by (unfold k,level;lia). destruct (first_gap k) as (E & Big). fold C in E,Big.
 pose proof (row_floor k n : C<=W) as LP.
 destruct (heights k n) as (_ & T & X). fold W h in T. fold W e in X.
 pose proof (height_room n (firstHeight k) ltac:(change (firstHeight k+3*lin3e35_kap.P0K k+5<=C<=firstHeight k+6*lin3e35_kap.P0K k+10);lia)) as Size. cbv zeta in Size. fold k C in Size.
 split;[exact Size|]. clearbody W e C h. unfold far_scale,Pnx. lia.
Qed.
End lin3zh0_arrive.

Module lin3v05_band.
Import lin3e35_kap.
Local Opaque P0K.
Lemma p0_pow k : 1<=k -> 3*P0K k+11=23*4^k.
Proof.
 intro K. induction K as [|k K IH].
 - vm_compute. reflexivity.
 - rewrite (lin3e212_short.next_scale k K),Nat.pow_succ_r'. lia.
Qed.
(* Both price recurrences become homogeneous after centering.
   Raising the level scales F by four, so the top price follows
   from a single quadratic in F. *)
Lemma centered k i : k=i+2 ->
 let T:=lin3e38_lvl.PL k i in let F:=4^i in
 N.to_nat 368*F=3*P0K k+11 /\ 3*T+8+8*F=N.to_nat 736*(F*F).
Proof.
 intros K T F. pose proof (p0_pow k ltac:(lia)) as P.
 replace k with (2+i) in P at 2 by lia. rewrite Nat.pow_add_r in P. change (4^2) with 16 in P. fold F in P.
 split;[lia|]. unfold T.
 pose proof (lin3e690_price.pl_balance k i) as A. fold F in A. unfold PK in A. nia.
Qed.
(* The contact row of level k is its row i = k-2. From level 3 on, where the root itself is that row. *)
Lemma row_prices k i : 1<=i -> k=i+2 ->
 let T:=lin3e38_lvl.PL k i in let F:=4^i in
 N.to_nat 368*F=3*P0K k+11 /\ k<=P0K k /\
 F*PK k<=T /\ T+3<=F*(PK k+3) /\ P0K (S k)=4*P0K k+11 /\
 lin3e38_lvl.PL (S k) (S i)=16*T+40+32*F /\ 4<=F.
Proof.
 intros I K T F.
 destruct (centered k i K) as (E & A). fold T F in E,A.
 destruct (centered (S k) (S i) ltac:(lia)) as (E' & B).
 rewrite Nat.pow_succ_r' in E',B. fold F in E',B.
 replace (4*F*(4*F)) with (16*(F*F)) in B by ring.
 assert (Rise:4<=F /\ i<=F).
 { split;[exact (Nat.pow_le_mono_r 4 1 i ltac:(lia) I)|exact (Nat.lt_le_incl _ _ (Nat.pow_gt_lin_r 4 i ltac:(lia)))]. }
 clearbody F T. unfold PK in *. repeat split;lia.
Qed.
(* Level n+4 has n rows above the root. This holds from level 4 on. *)
Lemma level_prices k n : k=n+4 ->
 let T:=lin3e38_lvl.PL k (2+n) in let F:=4^(2+n) in
 368*F=3*P0K k+11 /\ 16*(2*P0K k+2)<=T /\ n+4<=P0K k /\
 F*PK k<=T /\ T+3<=F*(PK k+3) /\ P0K (S k)=4*P0K k+11 /\
 lin3e38_lvl.PL (S k) (2+S n)=16*T+40+32*F /\ 256*(n-1)<=F.
Proof.
 intros K T F. destruct (row_prices k (2+n) ltac:(lia) ltac:(lia)) as (E & S1 & Lo & Hi & N1 & N2 & _). fold T F in E,Lo,Hi,N2.
 assert (Rise:256*(n-1)<=F /\ 16<=F).
 { destruct n as [|[|i]];[unfold F;split;apply Nat.leb_le;reflexivity..|]. pose proof (lin3v06_grow.pow_lin i) as Li.
   change (1024*(i+1)<=4*F) in Li. lia. }
 pose proof (Nat.mul_le_mono_r 16 F (PK k) ltac:(lia)).
 change (2+S n) with (S (2+n)). clearbody F T. unfold PK in *. repeat split;lia.
Qed.
End lin3v05_band.

Module lin3f49_tail.
Import lin3r_rules lin3zh0_arrive lin3e20_zone lin3e221_loop lin3e35_kap.
Local Opaque altitude lower.
Local Open Scope string_scope. Local Open Scope nat_scope.
(* The suffix behind a contact row of size T measures between seven and eight
   times T, less seven times P0K at the lower end. *)
Definition behindRow k T N := 7*T<=N+7*P0K k /\ N<=8*T.
Definition tailWidth n := behindRow (level n) (lin3e38_lvl.PL (level n) (2+n)).

Import lin3e540_entry lin3zh0_arrive.
(* The widths of the far side and of both registers add, with a
   correction from 0 to 2 at either contact. *)
Theorem history n v (Tail:nat->Prop) src :
 let k:=level n in let N:=v+altitude k n+Pnx (lin3e38_lvl.PL k (2+n))+2 in
 entrance n v src -> (forall x,N<=x<=N+4 -> Tail x) ->
 exists dst,src -[tm]->+ dst /\ lin3e623_top.tenth false n Tail dst.
Proof.
 intros k N (Low & High & j & gd & Top & Room & Start) Fits. fold k in Low,High,Top,Room.
 assert (K:k=n+4) by (unfold k,level;lia). destruct (sizes n v Low High) as (Size & Le & Min & Far & Lo & Hi). fold k in Size,Le,Far,Lo,Hi.
 pose proof (lin3e491_instances.right_finite j v) as Finite.
 destruct (lin3e623_top.row_sizes k _ n (proj1 Size) ltac:(clear - Size;lia)) as (Scale & _).
 refine (lin3e623_top.ten_visits false n (firstHeight k) (v+altitude k n) _ gd _ Tail src Size (conj Lo Hi) (le_n _)
   (lin3h13_trains.train_contacts _ Finite) _ _
   (lin3e607_seed.first_register n _ gd _ src Finite ltac:(fold k;lia) (proj1 (Nat.add_le_mono_r _ _ 3) Le) Room Start)).
 - intros g I B0 l x Money Mid Sum Hold.
   exact (lin3e626_cross.cross_leaf j v (S (lin3e38_lvl.PL k (2+n))) _ g I B0 l x ltac:(lia) Far
     (conj (proj1 Money) (Z.le_trans _ _ _ (proj2 Money) Top)) Scale Mid Sum Hold).
 - intros x X. apply Fits. unfold N. cbv zeta in X. fold k in X. lia.
Qed.
Theorem history_v n v src : entrance n v src ->
 exists dst,src -[tm]->+ dst /\ lin3e623_top.tenth false n (tailWidth n) dst.
Proof.
 intro A. refine (history n v _ src A _). destruct A as (Lo & Hi & _).
 destruct (heights (level n) n) as (Big & D & HA).
 destruct (lin3v05_band.level_prices (level n) n ltac:(unfold level;lia)) as (_ & _ & Few & _).
 intros x X. unfold tailWidth,behindRow. unfold Pnx in X. lia.
Qed.
End lin3f49_tail.

Module lin3v05_end.
Import lin3e221_loop lin3e20_zone.
Import lin3zh0_arrive.
Lemma limit_lin P a : a<=P -> 16*(a*P)<=lin3e714_train.limit P.
Proof.
 intro A. unfold lin3e714_train.limit. rewrite Nat.pow_2_r.
 pose proof (Nat.mul_le_mono_r _ _ P A). nia.
Qed.
(* What the register at the rear must satisfy to start level n+4. *)
Definition endBounds n Pc q p :=
 let k:=level n in let a:=altitude k n in
 lin3e740_train.trainRoom Pc q p /\ 66<=q /\ Pc+8<=a /\
 lower k n+20<=q+p+2 /\ q+p+5+5<=a.

(* The contact row of the level before pays for this, whatever the kind of that level. For n = 0 that is level 3, where the root is the contact row. *)
Lemma end_facts n p :
 let k:=pred (level n) in let T:=lin3e38_lvl.PL k (S n) in let C:=Pnx T in lin3f49_tail.behindRow k T p ->
 (128<=p /\ p+2<=PEof C /\ 21*T+p+5<=lin3e714_train.limit p) /\
 forall y,9*T<=y<=20*T+26 -> endBounds n (PEof C) y p.
Proof.
 intros k T C Range. assert (K:k=S n+2) by (unfold k,level;lia).
 unfold lin3f49_tail.behindRow in Range.
 destruct (lin3v05_band.row_prices k (S n) ltac:(lia) K) as (F & Hz & HT & _ & P & Next & F4). fold T in HT,Next.
 unfold lin3e35_kap.PK in HT. pose proof (Nat.mul_le_mono_r _ _ (2*lin3e35_kap.P0K k+2) F4) as T8.
 destruct (heights (S k) n) as (_ & D & A). change (2+n) with (S (S n)) in D,A.
 assert (Big:487<=lin3e35_kap.P0K k) by lia.
 pose proof (limit_lin p 4 ltac:(lia)).
 unfold endBounds,lin3e740_train.trainRoom,C,PEof,Pnx. cbv zeta.
 change (level n) with (S k).
 split;[repeat split;lia|intros y Y;repeat split;lia].
Qed.
End lin3v05_end.

Module lin3i12_fee.
Import lin3e41_tow lin3e722_price lin3e725_tag lin3e570_row lin3e570_block.
Lemma basic_early d r u i : plainRow d r -> (forall a,1<=a<u -> rowFund d r a) ->
 1<=i<u -> earlyPrice (dP d) (rowPrice d r i).
Proof.
 intros Pl F I. pose proof (lin3e288_class.max_width d (proj1 (proj1 Pl))) as M.
 destruct (price_bounds d r i (F i ltac:(lia))) as [L U].
 split;[exact L|]. split;[lia|].
 exact (plain_digit d r i (i/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)).
Qed.
End lin3i12_fee.

Module lin3i49_form.
Import lin3e565_seed lin3e41_tow lin3e42_fast lin3e20_zone lin3e570_row lin3e729_caller lin3e722_price.
Local Notation rowGap := lin3e566_stream.rowGap.
Local Opaque rowPrice returnFields.
Lemma lift_le n : forall P, P<=lin3f27_fold.liftP n P.
Proof.
 induction n as [|n IH];intro P;cbn [lin3f27_fold.liftP];[lia|]. specialize (IH (Pnx P)). unfold Pnx in *. lia.
Qed.
Section Slots.
Variables (d:ldat) (r:Z) (j:nat).
Hypothesis R : RegA (dP d).
Hypothesis D4 : dP d mod 4=0.
Hypothesis L : (2<=dlam d)%Z.
(* The gap that comes back from a call is deep, and its last digit is three. *)
Lemma row_gap : (forall i,1<=i<thirdDate j -> earlyPrice (dP d) (rowPrice d r i)) ->
 (4*lin3e93_sweep.p4 (Pnx (dP d))<=Z.of_N (rowGap d r j)<=32*lin3e93_sweep.p4 (Pnx (dP d)))%Z /\ lin3e105_skel.rN (rowGap d r j)=3.
Proof.
 intro Pay. rewrite <-(lin3e570_block.kept_gap d r j L).
 unfold lin3e570_slots.keptAt,lin3e570_slots.feeAt,lin3e525_tick.returnGap,lin3e566_core.localDate.
 destruct (lin3e724_tok.returned_band (dP d) (rowPrice d r (S (5+4*j))) (rowPrice d r (S (S (5+4*j)))) (rowPrice d r (5+4*j+3)) R D4) as (B & M);
  [apply Pay;unfold thirdDate;lia..|].
 pose proof (lin3f27_link.p4_nonneg (Pnx (dP d))).
 split;[lia|]. apply Nat2Z.inj. unfold lin3e105_skel.rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z. lia.
Qed.
End Slots.
End lin3i49_form.

Module lin3i48_shape.
Import lin3e20_zone lin3e223_place.
Local Open Scope string_scope. Local Open Scope nat_scope.
Lemma lift_price k M : lin3f27_fold.liftP M (Pnx (upperP k))=lin3e38_lvl.PL k (2+M).
Proof.
 change (Pnx (upperP k)) with (lin3e38_lvl.PL k 2). generalize 2.
 induction M as [|M IH];intro j.
 - rewrite Nat.add_0_r. reflexivity.
 - rewrite Nat.add_succ_r. exact (IH (S j)).
Qed.
End lin3i48_shape.

Module lin3v05_front.
Import lin3e137_cnt.
Lemma cnt_closed m :
 46*4^(m+2)<=6*cntA m false+3*m+22 /\ 6*cntA m false+3*m+19<=46*4^(m+2).
Proof.
 pose proof (cnt_half m) as H. pose proof (lin3k_phi.Lp_Z m) as L.
 replace (4^Z.of_nat (S m))%Z with (Z.of_nat (4^S m)) in L by (rewrite Nat2Z.inj_pow;reflexivity).
 replace (m+2) with (S (S m)) by lia. change (4^S (S m)) with (4*4^S m).
 pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia.
Qed.
End lin3v05_front.

Module lin3v05_step.
Import lin3e20_zone lin3e671_law lin3e35_kap.
Local Opaque rootDateO.
Theorem limit_top k n : k=n+4 -> 48*lin3e38_lvl.PL k (2+n)<=lin3e714_train.limit (Pnx (PK k)).
Proof.
 intro K. destruct (lin3v05_band.level_prices k n K) as (HF & _ & _ & _ & L2 & _). cbv zeta in HF,L2.
 assert (A:4^(2+n)<=Pnx (PK k)) by (unfold Pnx,PK;lia).
 pose proof (lin3v05_end.limit_lin (Pnx (PK k)) (4^(2+n)) A) as L.
 assert (B:3*(PK k+3)<=Pnx (PK k)) by (unfold Pnx,PK;lia).
 pose proof (Nat.mul_le_mono_l _ _ (4^(2+n)) B) as M.
 lia.
Qed.
End lin3v05_step.
