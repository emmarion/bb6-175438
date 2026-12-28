(* 18 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c6_to_z09_h2 d0_to_e18_cycle e0_to_e0_fastphi e112_to_e216_room e126_to_e133_vlife e126_to_e402_gate e131_to_f79_base
 e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e206_to_e482_bill e206_to_e618_low e210_to_e690_price e221_to_e308_gate
 e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue
 e311_to_e525_entry e37_to_e127_toti e39_to_e311_floor e39_to_w48_pow e407_to_e490_ten e415_to_e415_join e478_to_e478_gen e494_to_h10_route e495_to_e498_short
 e508_to_e510_size e50_to_e87_run e53_to_e231_rear e540_to_e559_prefix e556_to_i44_tape e558_to_e583_call e595_to_e595_mass e595_to_e595_range
 e59_to_f07_parent e724_to_xv5_poly e741_to_v07_marg e84_to_e734_frozen e93_to_e191_boundary e98_frz0_to_wake e98_to_e106_ev f10_to_f10_stage h17_to_x17_mark
 r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h61_kind.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e366_train lin3e227_relay lin3e281_clear lin3e20_zone lin3e279_rows lin3b2_rle lin3h05_origin
 lin3h07_young lin3e233_train lin3h07_free lin3e233_mark lin3e93_sweep lin3e583_pass lin3e526_stop lin3e42_fast lin3e626_kind lin3e626_leaf lin3e626_direct
 lin3e292_room.
Local Open Scope nat_scope.
Local Opaque cleared zoneT roomAtO.
Definition farK n Fb (s:suffixKind) p Q z c :=
 exists R, suffix s p=den R 0inf /\ freeAtT n Fb R Q z c.
Lemma near_kind n Fb s p Q h a p0 z b w c :
 lin3e368_origin.origin true<=Q -> roomAtO true n (Q+h-1) ->
 lin3e583_pass.routeActions (upperP (level n)) (atDateO true (level n)) Q h a p0 z b p0 w ->
 farK n Fb s p Q z c ->
 exists dst, c -[tm]->* dst /\ farK n Fb s p (Q+h) w dst.
Proof.
 intros O Room Route (R & Far & Free).
 destruct (free_actionsO true n Fb R Q h a p0 z b w c Room Route Free) as (dst & Run & A).
 exists dst. split;[exact Run|]. exists R. exact (conj Far A).
Qed.
Theorem exit_kind n Fb Q d ds row t c s p P :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let q:=child_size (d::ds) in let rho:=bres (leafReading (d::ds) (row::t) rr) in
 dP d=upperP ka -> RegA P -> q=S (Pnx P) -> directGuard s p q ->
 roomAtO true n Q ->
 shortPath d ds row t rr ->
 farK n Fb s p Q (zoneT (d::ds) (row::t) []) c ->
 exists a dst, (2<=a)%N /\ payBand p q (N.to_nat (a-2)) /\ c -[tm]->+ dst /\
  farK n Fb (nextKind s rho) (nextSize s p q rho) (S Q)
    (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr q rho E Reg Child G Room H (R & Far & Free).
 destruct (read_exit true n Fb Q d ds row t R c (payBand p q)
             (suffix (nextKind s rho) (nextSize s p q rho)) Room E H Free)
   as (R' & v & dst & Tail & Band & Run & End).
 { intros l src Mid Cap Hold. rewrite <-Far in Hold.
   exact (direct_leaf s p q _ _ _ _ G Mid Cap Hold). }
 exists (N.of_nat (v+2)),dst. replace (N.to_nat (N.of_nat (v+2)-2)) with v by lia.
 split;[lia|]. split;[exact Band|]. split;[exact Run|].
 exists R'. exact (conj Tail End).
Qed.
Lemma guard_three s p q e :
 22<=e -> e+6<=q -> q<=2*e-5 ->
 ((s=PlainB /\ p+2=e) \/ (s=DeathTrain /\ p+2=e) \/ (s=FrozenV /\ p=e)) ->
 directGuard s p q.
Proof.
 intros A B C [(-> & E)|[(-> & E)|(-> & E)]];cbn [directGuard];
  unfold separation,lin3e233_mark.scales3;lia.
Qed.
Lemma next_three s p q rho e :
 ((s=PlainB /\ p+2=e) \/ (s=DeathTrain /\ p+2=e) \/ (s=FrozenV /\ p=e)) ->
 let s':=nextKind s rho in let p':=nextSize s p q rho in
 (s=DeathTrain /\ s'=PlainB /\ p'+2=e+q+3) \/
 (s=PlainB /\ Nat.even rho=true /\ s'=DeathTrain /\ p'+2=e+q+1) \/
 (s=PlainB /\ Nat.even rho=false /\ s'=FrozenV /\ p'+2=e+q+3) \/
 (s=FrozenV /\ Nat.even rho=true /\ s'=PlainB /\ p'+2=e+q+3) \/
 (s=FrozenV /\ Nat.even rho=false /\ s'=DeathTrain /\ p'+2=e+q+3).
Proof.
 intros [(-> & E)|[(-> & E)|(-> & E)]];cbn [nextKind nextSize];
  unfold lin3e292_choose.sizeAt,lin3e292_choose.heightAt,lin3e292_choose.widthAt,lin3e292_end.extent,
    lin3e366_train.sizeD,lin3e233_train.z3;
  destruct (Nat.even rho);cbn [negb];intuition lia.
Qed.
End lin3h61_kind.

Module lin3h62_rows.
Import Znumtheory Zpow_facts lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Definition kindCase (kd:lin3e93_sweep.kd) (sk:lin3e626_kind.suffixKind) (pk t e1:nat) :=
 (kd=KVk /\ sk=lin3e626_kind.PlainB /\ pk+2=e1 /\ pk<=t<=e1) \/
 (kd=KEk /\ sk=lin3e626_kind.DeathTrain /\ pk+2=e1 /\ t=e1) \/
 (kd=K1k /\ sk=lin3e626_kind.FrozenV /\ pk=e1 /\ t=e1+1).
End lin3h62_rows.

Module lin3h21_fail.
Import lin3e626_leaf lin3r_rules lin3b2_rle lin3c3_marker lin3e107_cfold lin3e197_span lin3e213_train lin3e221_loop lin3e223_place lin3e227_relay
 lin3e233_pass lin3e233_mark lin3e233_train lin3e249_guard lin3e249_fall lin3e279_rows lin3e281_clear lin3e41_tow lin3e526_stop lin3e190_merge lin3e626_kind
 lin3e631_shape lin3e631_frozen lin3h05_origin lin3h07_young lin3e233_end lin3h09_down lin3h09_side lin3h10_exit lin3h11_token lin3h12_token lin3h61_kind
 lin3e93_sweep lin3e247_value lin3e9_inv lin3r_round.
Local Open Scope nat_scope.
Definition failTok q p b v I B :=
 token5 (3+z3 q p) v (debt5 q p I b) (B+olen1 (lastObj p (paidG p))+(b-paidG p)).
Definition failT ds ss r p b v := failTok (child_size ds) p b v (leafReading ds ss r) (leafMass ds ss r).
Definition bandV z (a:N) := (p4 z<=Z.of_N (a-2) /\ Z.of_N a<=64*p4 z)%Z.
Lemma band_grid z (a:N) : bandV z a ->
 exists t, z<=t<=z+2 /\ (p4 t<=Z.of_N a<=11*p4 t)%Z.
Proof.
 intros (Lo & Hi).
 assert (E1:p4 (z+1)=(4*p4 z)%Z) by (replace (z+1) with (S z) by lia;apply fourS).
 assert (E2:p4 (z+2)=(16*p4 z)%Z) by (replace (z+2) with (S (S z)) by lia;rewrite !fourS;ring).
 destruct (Z_le_gt_dec (Z.of_N a) (4*p4 z)) as [A|A].
 - exists z. split;[lia|]. lia.
 - destruct (Z_le_gt_dec (Z.of_N a) (16*p4 z)) as [B|B].
   + exists (z+1). split;[lia|]. rewrite E1. lia.
   + exists (z+2). split;[lia|]. rewrite E2. lia.
Qed.
Theorem finish_short n Fb Q d ds row t c p b v s R :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let j:=child_size (d::ds) in let f:=3+z3 j p in
 let D:=debt5 j p (leafReading (d::ds) (row::t) rr) b in
 let B:=amount5 p b (leafMass (d::ds) (row::t) rr) in
 (match s with Swept _=>False | _=>True end) ->
 dP d=upperP ka -> scales3 j p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 j p))%Z -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 mk6 *> behind (S (S p)) b (suffix s (v-1))=den R 0inf ->
 freeAtT n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists a dst, (2<=a)%N /\ evenAmount s f v D B a /\ c -[tm]->+ dst /\
 farK n Fb (evenKind s) (evenWidth s (v-1) f) (S Q)
   (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr j f D B Inside E Size K Band Room H Far Free.
 assert (Pd:paidG p<=b) by (pose proof (paidG_eq p);lia).
 destruct (paid_stop n Fb R Q d ds row t c p b _ E Size Pd Room H Far Free)
   as (Mid & Cap & Bs & src & (W & Z & u & Rep & Mass & ->) & Shift).
 pose proof (amount5_bound _ _ _ _ Size Cap Band) as Bound.
 change (Z.of_nat B<=p4 f)%Z in Bound. pose proof (four_pos f).
 destruct (contact5 j p _ b W Z u (ls (freeLeftT n Fb Q) (btoks Bs)) (suffix s (v-1)) Size Mid Band Rep)
   as (Within & Ready).
 assert (Eq:full KE [] W u (N.to_nat Z+(b-paidG p))=B).
 { unfold B,amount5,full. fold ka rr in Mass. cbn [clS after3] in Mass. rewrite <-Mass. apply Nat.add_assoc. }
 unfold lin3e247_paid.paid4 in Ready. fold (paidG p) in Ready. rewrite Eq in Ready.
 destruct (finish_even s f v D B _ _ Inside K Within ltac:(lia) Ready)
   as ((T & Tail) & a & out & Two & Paid & End & Exit).
 rewrite Tail in Exit.
 destruct (Shift T a _ Two End Exit) as (dst & Run & Next).
 exists a,dst. split;[exact Two|]. split;[exact Paid|]. split;[exact Run|].
 exists T. exact (conj Tail Next).
Qed.
Theorem exit_fail_exact n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in let a:=Z.to_N (failT (d::ds) (row::t) rr p b v) in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 roomAtO true n Q ->
 shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b (lin3e52_even.fzV (S v) 0inf) Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, (2<=a)%N /\ bandV (v+f) a /\ c -[tm]->+ dst /\
 farK n Fb PlainB (v+f) (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr f a E Size K Band Room H (_ & R & Far & Free).
 assert (V:1<=v) by (destruct K as ((P & _) & _);clear - P;lia).
 assert (Rear:mk6 *> behind (S (S p)) b (suffix FrozenV (v-1))=den R 0inf).
 { cbn [suffix]. replace (S (v-1)) with v by lia. exact Far. }
 destruct (finish_short n Fb Q d ds row t c p b v FrozenV R I E Size K Band Room H Rear Free)
   as (y & dst & Two & (Price & Paid) & Run & Next).
 assert (Eq:a=y).
 { change (Z.of_N y=failT (d::ds) (row::t) rr p b v) in Price.
   unfold a. rewrite <-Price,N2Z.id. reflexivity. }
 rewrite Eq. unfold evenWidth in Next. cbn [evenKind] in Next. fold f in Next.
 replace (v-1+f+1) with (v+f) in Next by lia.
 exists dst. exact (conj Two (conj Paid (conj Run Next))).
Qed.
End lin3h21_fail.

Module lin3i32_birth.
Import lin3e20_zone lin3e297_threshold lin3e41_tow lin3e42_fast lin3e525_tick lin3e558_action lin3e570_row lin3e570_slots lin3e570_lift lin3e572_start
 lin3e583_lift lin3h50_lift.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Lemma new_loose P p v :
 RegA P -> (4100<=v-lin3e227_upper.tollL (Pnx P))%Z -> actionAt (Pnx P) v false p [] false p (singleton (Pnx P) v).
Proof.
 intros R B. pose proof (proj2 (costs_positive _ (proj2 (proj2 R)))).
 apply onward. apply RiseTop;[unfold Pnx;lia|lia|lia].
Qed.
Theorem birth_longD d r G w (a:bool) (p y:nat) :
 let P:=dP d in let u:=sentAt d r 5 G in
 RegA P -> routeGate d r 5 G -> (4100<=u-lin3e227_upper.tollL (Pnx P))%Z -> emptySlots d r 5 G w [] ->
 exists z,routeActionsD P (rowIn d r) 5 4 a p y w a p y z /\
   emptySlots d r 9 (keptAt d r 5) z (singleton (Pnx P) u).
Proof.
 intros P u R G0 N E.
 destruct (action_still _ _ _ _ _ _ _ _ (new_loose P p u R N) eq_refl) as (Ri & _).
 exact (route_fourD d r 5 G w a p y [] a p y _ R eq_refl G0 E
   (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri))).
Qed.
End lin3i32_birth.

Module lin3f83_kind.
Import lin3e17_val lin3e0_fastphi lin3e714_reserve lin3e136_foldv lin3e740_end lin3e707_cost lin3e714_train lin3f10_guard lin3e626_kind lin3e126_foldz
 lin3e93_sweep lin3f43_vend lin3e105_skel.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma vendV_head Hd q I g k' Hd' q' I' :
 vendV (KE,Hd,q,I) g=Some (k',Hd',q',I') -> (length Hd=1 -> length Hd'=0) /\ (length Hd=0 -> length Hd'=1).
Proof.
 intro E. destruct Hd as [|hd [|i l]];cbn [vendV] in E;
 repeat match type of E with context[if ?c then _ else _] => destruct c end;
 try discriminate;inversion E;subst;cbn [length];split;intro;try reflexivity;try discriminate.
Qed.
Lemma vtrain_after3 r P h1 q1 p a :
 rOK r -> 128<=P -> p<=P -> 64<=q1 -> q1+p+3<=limit P ->
 margin r (p4 P) KE h1 q1 4 a ->
 exists d h' q',vobjZ a (ZV (dtsN (S p)) (N.of_nat (finishPay P)))=Some d /\
 margin r (p4 P) KE h' q' (rN (N.of_nat (finishPay P))) d /\ q1+p+2<=q'<=q1+p+4 /\
 (h1=1 -> h'=0) /\ (h1=0 -> h'=1).
Proof.
 intros R0 L LP Q Y F. pose proof R0 as [R1 _].
 pose proof (big_price P L) as B.
 destruct (pay_train r P KE h1 q1 4 a (S p) R1 L ltac:(discriminate) ltac:(lia) Q (N2Z.is_nonneg _) F) as (u & Train & Next). replace (q1+S p) with (S q1+p) in Next by lia.
 pose proof (small_cost P (S q1+p) L ltac:(unfold limit in Y;lia)) as C.
 assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (vend_e2 r (p4 P) h1 (S q1+p) 2 u (N.of_nat (finishPay P)) R0 B ltac:(lia) ltac:(lia) Next)
    as (d & h' & q' & O & Good & Sz).
 exists d,h',q'. split;[|split;[exact Good|split;[lia|]]].
 - cbn [vobjZ]. rewrite Train. exact O.
 - destruct u as [[[uk uh] uq] uI]. destruct d as [[[dk dh] dq] dI].
   destruct Next as [(Ek & Lu & _) _]. destruct Good as [(_ & Ld & _) _]. subst uk.
   pose proof (vendV_head _ _ _ _ _ _ _ _ O) as [HA HB]. rewrite Lu in HA,HB. rewrite Ld in HA,HB. exact (conj HA HB).
Qed.
Definition endKind (kind:suffixKind) (hh:nat) (k':kd) (h':nat) : Prop :=
 match kind with
 | DeathTrain => k'=KV /\ h'=hh
 | PlainB => k'=K1 /\ h'+hh=1
 | FrozenV => k'=KE /\ h'=hh
 | _ => False
 end.
End lin3f83_kind.

Module lin3f83_class.
Import lin3e93_sweep lin3f83_kind.
Local Open Scope nat_scope.
Definition kinds8 (kd:lin3e93_sweep.kd) (hd:nat) : Prop :=
 (kd=KV /\ hd=0) \/ (kd=K1 /\ hd=1) \/ (kd=KE /\ hd=0).
Lemma endKind_kinds8 kind kd hd : endKind kind 0 kd hd -> kinds8 kd hd.
Proof.
 unfold kinds8. destruct kind;cbn [endKind];intro H;[contradiction| | | ].
 - left. exact H.
 - right. left. split;[tauto|lia].
 - right. right. exact H.
Qed.
End lin3f83_class.

Module lin3h23_blank.
Import Individual62 lin3r_round lin3t_round lin3b1_jump lin3w_episodes lin3e93_sweep lin3e714_reserve lin3f07_parent lin3e197_span lin3f83_class lin3e82_tok
 lin3e626_kind lin3c3_marker.
Local Open Scope nat_scope.
Lemma dead_split w r : deadTail w r = rs [T1;T0] ([S0]^^w *> r).
Proof.
 unfold deadTail. change (T1::T0::repeat Tp w) with ([T1;T0]++repeat Tp w).
 rewrite <-lin3w_episodes.rs_rep_nil,!rs_flat. unfold flat. rewrite flat_map_app,Str_app_assoc. reflexivity.
Qed.
Definition shortSuffix k :=
 match k with KE=>PlainB | K1=>DeathTrain | KV=>FrozenV end.
Definition shortGap k b := match k with K1=>S b | _=>b end.

Theorem short_tail r X k hd v a st p b :
 1<=v -> lin3e714_reserve.margin r X k hd (S v) a st -> kinds8 k hd ->
 mk6 *> behind p b (endTail st) =
 mk6 *> behind p (shortGap k b) (suffix (shortSuffix k) (v-1)).
Proof.
 intros V [F _] K. destruct st as [[[x Hd] q] Iv]. destruct F as (-> & Len & -> & _).
 destruct K as [[-> ->]|[[-> ->]|[-> ->]]].
 - destruct Hd;[|discriminate]. cbn [shortGap shortSuffix suffix].
   replace (S (v-1)) with v by lia. reflexivity.
 - destruct Hd as [|h [|]];try discriminate.
   cbn [shortGap shortSuffix suffix endTail]. rewrite dead_split.
   replace (S (v-1)) with v by lia. unfold behind.
   replace (S b) with (b+1) by lia. rewrite zsplit. reflexivity.
 - destruct Hd;[|discriminate]. cbn [shortGap shortSuffix suffix endTail kT tc].
   replace (S v-1) with v by lia. replace (S (v-1)) with v by lia. reflexivity.
Qed.
End lin3h23_blank.

Module lin3i32_fail.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e227_relay lin3e233_mark lin3e233_train lin3e242_limit lin3e249_guard lin3e279_rows lin3e281_clear
 lin3e41_tow lin3e526_stop lin3e631_shape lin3e631_frozen lin3e93_sweep lin3h05_origin lin3h09_side lin3h21_fail lin3h23_blank lin3h61_kind lin3h62_rows.
Local Open Scope nat_scope.
Lemma paid_kind k f v D B a :
 1<=v -> evenAmount (shortSuffix k) f v D B a ->
 let s:=shortSuffix k in
 exists t, (p4 t<=Z.of_N a<=11*p4 t)%Z /\
 kindCase k (evenKind s) (evenWidth s (v-1) f) t (2+v+f).
Proof.
 intros V Paid s. unfold s,evenWidth,kindCase. destruct k;cbn [shortSuffix evenKind] in *.
 - exists (finalSize f v). split;[exact Paid|].
   right. left. unfold finalSize. repeat split;lia.
 - exists (v+f+3). split;[exact Paid|].
   right. right. repeat split;lia.
 - destruct (band_grid _ _ (proj2 Paid)) as (t & Range & Bound).
   exists t. split;[exact Bound|]. left. repeat split;lia.
Qed.

Theorem fail_shortK n Fb Q d ds row t c p b v r0 X kd hd bb st :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let j:=child_size (d::ds) in let f:=3+z3 j p in let e1:=2+v+f in
 let zone:=fun a=>zoneT (d::ds) (cleared (d::ds) (row::t) rr a) [] in
 dP d=upperP ka -> scales3 j p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b /\ Z.of_nat b<p4 (z3 j p))%Z ->
 roomAtO true n Q ->
 shortPath d ds row t rr ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 irrFar n Fb true (S (S p)) b (lin3f07_parent.endTail st) Q (zoneT (d::ds) (row::t) []) c ->
 exists sk pk tt (a:N) dst, (2<=a)%N /\ (p4 tt<=Z.of_N a<=11*p4 tt)%Z /\ c -[tm]->+ dst /\
  farK n Fb sk pk (S Q) (zone a) dst /\ kindCase kd sk pk tt e1.
Proof.
 intros ka rr j f e1 zone E Sc K5 Band Room St Mg Kn (_ & R & Far & Free).
 assert (V:1<=v) by (destruct K5 as ((V10 & _) & _);clear - V10;lia).
 unfold farSide in Far. rewrite (short_tail _ _ _ _ _ _ _ _ _ V Mg Kn) in Far.
 assert (Range:(2*p4 p<=Z.of_nat (shortGap kd b)<=p4 (z3 j p))%Z)
   by (destruct kd;cbn [shortGap];clear - Band;lia).
 destruct (finish_short n Fb Q d ds row t c p (shortGap kd b) v (shortSuffix kd) R
     ltac:(destruct kd;exact I) E Sc K5 Range Room St Far Free)
   as (a & dst & Min & Paid & Run & End).
 destruct (paid_kind kd _ _ _ _ _ V Paid) as (tt & Bound & Case).
 do 2 eexists. exists tt,a,dst.
 exact (conj Min (conj Bound (conj Run (conj End Case)))).
Qed.
End lin3i32_fail.

Module lin3i32_tok.
Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e525_tick lin3e526_scan lin3e565_seed lin3e570_row lin3e570_slots
 lin3e570_lift lin3e570_ready lin3e570_chain lin3e257_budget lin3e258_forecast lin3e281_clear lin3e280_gap lin3e582_tick lin3e582_route lin3e526_child
 lin3e582_flow lin3e526_stop lin3e583_lift lin3e583_block lin3e93_sweep lin3h50_lift lin3h53_stack.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation shortPath := lin3e526_stop.shortPath.
Local Notation child_size := lin3e279_rows.child_size.
Local Notation cleared := lin3e281_clear.cleared.
Definition exitTok (P:nat) (r:Z) (j:nat) (z:list lev) (wf:N->list lev) : Prop :=
 exists d ds row ss, dP d=P /\ shortPath d ds row ss r /\ child_size (d::ds)=j /\
  z=zoneT (d::ds) (row::ss) [] /\ forall a, wf a=zoneT (d::ds) (cleared (d::ds) (row::ss) r a) [].
Lemma tok_top d r rs x g gf :
 let P:=dP d in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 5<=P -> scanned d r rs -> lastPaid P r rs=x -> (4100<=g)%N -> route P x g ->
 (4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (0<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z ->
 exitTok P r (S (Pnx P)) [lvOf P s] (fun a=>[lvOf P (empty_row d r s a)]).
Proof.
 intros P s U B <- F J R [A D].
 unfold P in J,R. rewrite (proj2 (proj2 B)) in J,R.
 assert (T:shortPath d [] s [] r).
 { split;[|exact (conj U (conj R D))]. exact (conj B (conj (conj eq_refl F) (conj J A))). }
 exists d,(@nil ldat),s,(@nil lst). split;[reflexivity|]. split;[exact T|]. split;[reflexivity|]. split;[reflexivity|].
 intro a. reflexivity.
Qed.
Lemma tok_transfer d r rs g gf j z wf :
 let P:=dP d in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 scanned d r rs -> (4100<=g)%N -> reserved d (lastPaid P r rs) g gf ->
 exitTok (Pnx P) (further P (lastPaid P r rs) g gf) j z wf ->
 exitTok P r j (lvOf P s::z) (fun a=>lvOf P (afterCarry P r rs g)::wf a).
Proof.
 intros P s S1 J Pay (f & ds & row & ss & D & S0 & Ej & Ez & Ew).
 assert (C:readyRow d r rs (sixGap P) g gf).
 { split;[exact S1|]. split;[exact (conj eq_refl J)|].
   rewrite <-(proj2 (proj2 S1)). exact (conj (proj1 Pay) (proj1 (proj2 Pay))). }
 destruct S1 as (B & F & L).
 assert (T:further P (lastPaid P r rs) g gf=forecast d r (brief s)).
 { unfold P,s. rewrite L. reflexivity. }
 assert (U:afterCarry P r rs g=empty_row d r s (coin d r s)).
 { unfold P,s,afterCarry. rewrite L. reflexivity. }
 exists d,(f::ds),s,(row::ss). split;[reflexivity|]. split.
 { rewrite T in S0. exact (conj C (conj D S0)). }
 split;[exact Ej|]. split;[rewrite Ez;reflexivity|].
 intro a. rewrite (Ew a),U,T. reflexivity.
Qed.
Lemma tok_four d r h G z t j wf (a:bool) (p y:nat) :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 exitTok (Pnx (dP d)) (sentAt d r h G) j t wf ->
 exists s wf', routeActionsD (dP d) (rowIn d r) h 3 a p y z a p y s /\
   exitTok (dP d) (rowIn d r (h+3)) j s wf' /\ List.tl s=t /\
   forall x, emptySlots d r (h+4) (keptAt d r h) (wf' x) (wf x).
Proof.
 intros R H F E V. destruct (four_rows d r h G z a p t H F E) as (W & Q & P & C & K). destruct (K R) as [D I0]. unfold sentAt in V. rewrite <-P in V.
 eexists _,_. exact (conj (proj2 (rows_still _ _ _ _ _ _ _ _ _ y W)) (conj (tok_transfer d _ _ _ _ j t wf Q C D V) (conj eq_refl (fun x=>I0 (wf x))))).
Qed.
Lemma one_tail d r h z t j wf (a:bool) (p y:nat) :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 overRow d r h z t ->
 exitTok (Pnx (dP d)) (childClock d r h) j t wf ->
 exists s wf', routeActionsD (dP d) (rowIn d r) (thirdDate h) 3 a p y z a p y s /\
   exitTok (dP d) (rowIn d r (thirdDate h+3)) j s wf' /\ List.tl s=t /\
   forall x, overRow d r (S h) (wf' x) (wf x).
Proof.
 intros R F T V. destruct (row_up d r h R F) as (Od & G & Q & K & E). unfold overRow in *. rewrite <-Q in V.
 destruct (tok_four d r _ _ z t j wf a p y R Od G T V) as (s & wf' & A & B & C & D). exists s,wf'.
 refine (conj A (conj B (conj C _))). intro x. rewrite E,<-K. exact (D x).
Qed.
Lemma botU_moved (l:rowsT) u0 k : botU (moved l k) (u0+k)=botU l u0+cnt l k.
Proof.
 destruct l as [|[[d r] h] l'];[reflexivity|]. cbn [moved botU cnt]. unfold thirdDate. lia.
Qed.
Lemma botP_moved (l:rowsT) P0 k : botP (moved l k) P0=botP l P0.
Proof. destruct l as [|[[d r] h] l'];reflexivity. Qed.
Lemma botF_moved (l:rowsT) f0 k : botF (moved l k) f0=botF l f0.
Proof. destruct l as [|[[d r] h] l'];reflexivity. Qed.
Lemma cnt_moved (l:rowsT) k q : cnt (moved l k) q=cnt l q.
Proof. induction l as [|[[d r] h] l' IH];[reflexivity|]. cbn [moved cnt]. rewrite IH. reflexivity. Qed.
Lemma cnt_add (l:rowsT) k q : cnt l (k+q)=cnt l k+cnt l q.
Proof. rewrite !cnt_len. lia. Qed.
Lemma cnt_pos (l:rowsT) q : 1<=q -> 1<=cnt l q.
Proof. intro H. rewrite cnt_len. pose proof (Nat.pow_nonzero 4 (length l) ltac:(lia)). nia. Qed.
Lemma linked_moved (l:rowsT) P0 f0 u0 k q : linked l P0 f0 u0 (k+q) -> linked (moved l k) P0 f0 (u0+k) q.
Proof.
 induction l as [|[[d r] h] l' IH];[exact (fun x=>x)|].
 intros (RA & Pay & EP & Ein & Lk). cbn [moved linked].
 split;[exact RA|]. split.
 { intros i Hi. apply Pay. rewrite cnt_moved in Hi. rewrite cnt_add. lia. }
 split;[rewrite botP_moved;exact EP|]. split;[|exact (IH Lk)].
 intro i. rewrite botF_moved,botU_moved.
 replace (botU l' u0+cnt l' k+i) with (botU l' u0+(cnt l' k+i)) by lia.
 replace (h+cnt l' k+i) with (h+(cnt l' k+i)) by lia. apply Ein.
Qed.
Lemma moved_moved (l:rowsT) k q : moved (moved l k) q=moved l (k+q).
Proof.
 induction l as [|[[d r] h] l' IH];[reflexivity|]. cbn [moved]. rewrite IH,cnt_moved,cnt_add. f_equal. f_equal. lia.
Qed.
Theorem tok_stack (l:rowsT) (a:bool) (p y:nat) : forall P0 f0 u0 j z t wf,
 linked l P0 f0 u0 1 -> stackOver l z t -> exitTok P0 (f0 u0) j t wf ->
 exists s wf', routeActionsD (botP l P0) (botF l f0) (botU l u0) (cnt l 1-1) a p y z a p y s /\
   exitTok (botP l P0) (botF l f0 (botU l u0+(cnt l 1-1))) j s wf' /\
   forall x, stackOver (moved l 1) (wf' x) (wf x).
Proof.
 induction l as [|[[d r] h] l' IH];intros P0 f0 u0 j z t wf Lk St V.
 - cbn [stackOver] in St. subst t. exists z,wf. cbn [botP botF botU cnt moved stackOver].
   split;[repeat split;reflexivity|]. split;[rewrite Nat.add_0_r;exact V|]. intro x. reflexivity.
 - destruct Lk as (RA & Pay & EP & Ein & Lk). destruct St as (y0 & O & St).
   destruct (IH P0 f0 u0 j y0 t wf Lk St V) as (s1 & wf1 & A1 & V1 & St1).
   pose proof (cnt_pos l' 1 (le_n _)) as C1. set (c1:=cnt l' 1-1) in *. assert (Ec:cnt l' 1=S c1) by (unfold c1;lia). clearbody c1.
   rewrite EP in A1,V1.
   pose proof (actions_shiftD _ _ (childClock d r) c1 _ h _ _ _ _ _ _ _ _
     (fun i _=>Ein i) A1) as A1'.
   destruct (route_chainD d r h c1 z y0 a p y a p y s1 RA (fun i Hi=>Pay i ltac:(lia)) O A1') as (w & A2 & O2).
   rewrite (Ein c1) in V1.
   destruct (one_tail d r (h+c1) w s1 j wf1 a p y RA (fun i Hi=>Pay i ltac:(lia)) O2 V1) as (s & wf' & A3 & V3 & _ & O3).
   exists s,wf'. cbn [botP botF botU cnt moved stackOver].
   replace (4*cnt l' 1-1) with (4*c1+3) by lia.
   split.
   { apply (lin3h12_route.actions_joinD _ _ (4*c1) _ 3 _ _ _ _ a p y w _ _ _ _ A2).
     replace (thirdDate h+4*c1) with (thirdDate (h+c1)) by (unfold thirdDate;lia). exact A3. }
   split.
   { replace (thirdDate h+(4*c1+3)) with (thirdDate (h+c1)+3) by (unfold thirdDate;lia). exact V3. }
   intro x. exists (wf1 x). split;[|exact (St1 x)].
   replace (h+cnt l' 1) with (S (h+c1)) by lia. exact (O3 x).
Qed.
End lin3i32_tok.

Module lin3i32_root.
Import lin3e257_budget lin3e255_tick lin3h15_e504_class Znumtheory Zpow_facts lin3e223_place lin3h12_route lin3e512_turn lin3e505_clock lin3h15_base
 lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step lin3h15_e525_depth lin3h16_e512_turn lin3h17_e512_turn lin3h17_e527_four lin3e20_zone lin3e34_tr
 lin3e525_tick lin3e257_gate lin3h15_e505_pay lin3h15_e505_clock lin3h16_e507_seq lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band
 lin3h18_cycle lin3h52_root lin3i32_tok.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque exitPay due.
Section Line.
Context {LINE_ : Line}.
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Theorem tok_tick ka Q m G g gf jc z wf :
 let v:fields:=(m,G,Some g,Some gf) in
 5<=ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v ->
 (exists i j k, enough (root ka i j k) (exitPay ka Q m) g gf) ->
 exitTok (Pnx (upperP ka)) (further (upperP ka) (exitPay ka Q m) g gf) jc z wf ->
 fundsAt ka (S Q) (advance ka Q v) /\
 exitTok (upperP ka) (due ka Q) jc (line ka Q v z) (fun a=>line ka (S Q) (advance ka Q v) (wf a)).
Proof.
 intros v K H O B E A. destruct (root_scan ka Q m G g gf (PeanoNat.Nat.lt_le_incl 4 _ K) H O B E) as (Fu & M & -> & Rg & Y & d & Ed & S1 & Pay). rewrite <-Y in Pay,A.
 split;[exact Fu|]. pose proof (tok_transfer d (due ka Q) (writes ka Q m) g gf jc z wf S1 Rg) as R. cbv zeta in R. rewrite Ed in R. specialize (R Pay A).
 unfold afterCarry in R. rewrite Y,drop_row in R by (assumption||lia). exact R.
Qed.
End Line.
Import lin3h12_route lin3e512_turn lin3e505_clock lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone lin3h15_e505_clock.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation bills_routeD := (@lin3h52_root.bills_routeD LINE_).
Theorem tok_root ka D G jc z wf :
 5<=ka -> rootLimit ka (2*D+7) -> rowReady ka D G ->
 exitTok (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) jc z wf ->
 exitTok (upperP ka) (due ka (2*D+3)) jc (line ka (2*D+3) (lastRow ka D G) z)
   (fun a=>line ka (2*(D+2)) (startRow (D+2) (refund ka D)) (wf a)) /\
 (forall x (b:bool) (s g:nat), routeActionsD (upperP ka) (due ka) (2*(D+2)) 3 b s g
    (line ka (2*(D+2)) (startRow (D+2) (refund ka D)) (wf x)) b s g
    (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) (wf x))) /\
 rowReady ka (D+2) (refund ka D).
Proof.
 intros K H (F & O & B) R. assert (K6:5<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by exact (prior_limit ka (2*D+3) (2*D+7) (PeanoNat.Nat.lt_le_incl 4 _ K6) ltac:(lia) H).
 destruct (regular_gate ka D G (PeanoNat.Nat.lt_le_incl 4 _ K) (at_four ka D (PeanoNat.Nat.lt_le_incl 4 _ K6) H3) F) as (_ & h0 & Pay).
 rewrite <-far_save in Pay.
 pose proof (next_ordinary ka (2*D+3) _ O) as O1.
 revert O B O1. rewrite last_shape. intros O B O1.
 destruct (tok_tick ka (2*D+3) (S (S D)) _ (fee ka D) (far ka D G) jc z wf K6 H3 O B
   (ex_intro _ h0 (ex_intro _ h0 (ex_intro _ 3 Pay))) R) as (B1 & T1).
 assert (RF:advance ka (2*D+3) (S (S D),(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka D),Some (far ka D G))=
   startRow (D+2) (refund ka D)).
 { rewrite <-last_shape,restart_fields. replace (D+2) with (S (S D)) by lia. reflexivity. }
 rewrite RF in B1,T1,O1.
 replace (S (2*D+3)) with (2*(D+2)) in B1,T1,O1 by lia.
 assert (Bl:forall x, exists T:bills ka (2*(D+2)) 3 (line ka (2*(D+2)) (startRow (D+2) (refund ka D)) (wf x))
      (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) (wf x)),
    ordinary (2*D+7) (lastRow ka (D+2) (refund ka D)) /\ fundsAt ka (2*D+7) (lastRow ka (D+2) (refund ka D))).
 { intro x. pose proof (three_calls ka (D+2) (refund ka D) (wf x)) as C.
   destruct (priced_bills ka (2*(D+2)) 3 _ (wf x) _ (wf x) (PeanoNat.Nat.lt_le_incl 4 _ K6)
     ltac:(replace (2*(D+2)+3) with (2*D+7) by lia;exact H) O1 B1 C) as (T & O' & B').
   replace (2*(D+2)+3) with (2*D+7) in T,O',B' by lia. exists T. exact (conj O' B'). }
 split;[exact T1|]. split.
 - intros x b s g. destruct (Bl x) as (T & _). exact (bills_routeD ka 3 _ _ _ b s g T).
 - destruct (Bl 0%N) as (_ & O' & B').
   split;[exact (refund_rich ka D K H3)|].
   replace (2*(D+2)+3) with (2*D+7) by lia. exact (conj O' B').
Qed.
End Line.
End lin3i32_root.

Module lin3i32_exit.
Import Znumtheory Zpow_facts lin3r_rules lin3e35_kap lin3f07_parent lin3e221_loop lin3e532_budget lin3e93_sweep lin3e227_relay lin3h12_route lin3e526_stop
 lin3e512_turn lin3h15_base lin3h15_e505_step lin3e233_train lin3e41_tow lin3e281_clear lin3h14_open lin3e521_scale lin3e242_limit lin3e520_gaps
 lin3e226_space lin3h12_join lin3e288_class lin3e508_dist lin3e20_zone lin3e223_place lin3e34_tr lin3h17_e512_turn lin3h17_e546_cut lin3e525_tick
 lin3h22_values lin3e213_train lin3e42_fast lin3e570_row lin3e570_slots lin3e570_lift lin3e570_chain lin3e570_ready lin3e565_seed lin3e551_read lin3e558_quiet
 lin3h50_lift lin3h53_stack lin3i25_sizes lin3i25_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Import lin3i27_grow lin3e570_quiet lin3e564_small lin3e572_short lin3e560_bank lin3e552_scan lin3i32_tok lin3i32_fail.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Lemma pow4_pos c : 1<=4^c.
Proof. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia. Qed.
Local Opaque lin3h22_values.amountAt.
Section Fail.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Definition irrFailed (FbN:N) (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (c:Q*tape) : Prop :=
 let h:=8*4^m-3 in let D:=2*S (thirdDate h)+2 in
 exists sk pk tt (a:N) z y1 w,
  farK n FbN sk pk (2*D+3) (rowK ka D z) c /\ kindCase kd sk pk tt e1 /\
  (2<=a)%N /\ (p4 tt<=Z.of_N a<=11*p4 tt)%Z /\
  overRow d2 (amK ka) h z y1 /\ stackOver (moved (rU 0 m) 5) y1 w /\
  emptySlots (dsc m) (bT m) 5 (a-2) w [] /\ readyK ka D.
End Fail.
Import lin3h12_route lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Lemma two_amount ka (d2:ldat) W U K u : rowRect d2 W (amF ka) U K -> u<=U ->
 rowIn d2 (amK ka) u=@lin3h52_chain.amtD true ka (2*S u+2).
Proof.
 intros R H. rewrite lin3h52_tower.amt_call. symmetry.
 exact (lin3ex6u_c_h50_bridge.rect_input _ _ _ _ _ R u H).
Qed.
Import lin3h12_route lin3e512_turn lin3e20_zone lin3h17_e512_turn lin3i27_grow.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation z3 := lin3e233_train.z3.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation shortPath := lin3e526_stop.shortPath.
Local Notation cleared := lin3e281_clear.cleared.
Local Notation scales5 := lin3e249_guard.scales5.
Section Fail.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation irrFailed := (lin3i32_exit.irrFailed n d2 dsc).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Theorem irr_fail FbN m g (mid:Q*tape) v r0 X kd hd bb st :
 let E:=farE e C (S (S m)) in let f:=farX e C (S (S m)) in
 lin3i27_life.lineOK n d2 W U K (3*4^m-3+4^m) (4*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m -> S m+5<=5*P0K ka ->
 scales5 f v -> (38*p4 E<=Z.of_nat g)%Z -> (Z.of_nat g<p4 (f-3))%Z ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 irrTouched n d2 dsc FbN (lin3f07_parent.endTail st) m g mid ->
 exists dst, mid -[tm]->+ dst /\ irrFailed FbN m kd (2+v+f) dst.
Proof.
 intros E f L T HJ K5 Res Top Mg Kn (z & y1 & tok & Far & O & St & Pr & Pres & Rd).
 pose proof (pow4_pos m) as Pm.
 pose proof (level_rows n (S m) HJ) as (Sp & _ & Sc).
 destruct (lin3ex6u_c_i27_grow.tower_start n d2 dsc m T) as (RA & Pay0 & LA & IB).
 destruct T as (EP & Lk & Bot & Clk & _). cbn [lowD lowR] in Clk.
 destruct L as (K7 & Room & Lim & EP2 & R & HU & HK).
 assert (K6:4<=ka) by lia.
 pose proof (farX_pos e C (S m)) as X1.
 set (p:=farX e C (S m)-1) in *. assert (Ep:S p=farX e C (S m)) by (unfold p;lia).
 pose proof (far_touch e C (S m) p Ep) as EF. pose proof (far_life e C (S m) p Ep) as EL.
 fold E in EF,Sc. fold f in EL.
 change (rowP C (S (S m))) with (Pnx (rowP C (S m))) in Sc. rewrite <-EP in EF,EL,Sp,Sc.
 set (dn:=dsc m) in *. set (rn:=bT m) in *. set (P:=dP dn) in *.
 assert (EH:dbHeight P p=E-1).
 { rewrite <-EF. unfold dbHeight,lin3e371_end.endHeight,lin3e242_limit.finalSize. clear - P p;lia. }
 assert (E2:E=S (S (E-2))) by (rewrite <-EF;unfold lin3e242_limit.finalSize;(clear - P p;lia)).
 assert (Ef:f=3+z3 (S (Pnx P)) (E-2)).
 { rewrite <-EL,<-EF. unfold lin3e242_limit.finalSize. f_equal. }
 fold E in Far,Pr. rewrite <-EH in Pr.
 assert (U5:5<=P) by (pose proof (proj1 (proj1 RA));lia).
 destruct IB as (F & Lr & B).
 destruct (row_three dn rn 1 (N.of_nat (tok-2)) (fresh tok) true E
    (fun u V=>F u ltac:(lia)) Pres eq_refl) as (s & Wa & J & Tl & D).
 rewrite (odd_slots dn rn 1 _ eq_refl) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z9. rewrite Tl in Z9.
 set (s0:=(rowList dn rn 4,sixGap P,Some (feeAt dn rn 1),Some (savedAt dn rn 1 (N.of_nat (tok-2))))) in *.
 assert (Z0:s=[lvOf P s0]) by exact Z9. clear Z9.
 assert (C1:(4100<=feeAt dn rn 1)%N).
 { pose proof (proj2 J) as Ob. rewrite Z0 in Ob. apply read_stock in Ob. exact (proj2 Ob). }
 pose proof (row_slots_paid dn rn 4 (F 4 ltac:(clear;lia))) as Qs.
 pose proof (proj1 (proj2 (proj1 (proj1 Qs)))) as M.
 pose proof (price_cap dn rn 1 (F 1 ltac:(clear;lia))) as Kc.
 pose proof (low_contact P p tok (rowPrice dn rn 1) (rowPrice dn rn 2) RA Sp Pr
    ltac:(unfold P;(clear - E E2 Kc dn rn; lia)) (price_cap dn rn 2 (F 2 ltac:((clear; lia))))) as Xc.
 pose proof (tok_top dn (rowIn dn rn 4) (rowList dn rn 4) (rowPrice dn rn 4)
    (feeAt dn rn 1) (savedAt dn rn 1 (N.of_nat (tok-2))) U5 Qs (proj1 (price_position dn rn 4 M))
    C1 Lr B Xc) as V0.
 fold P in V0. fold s0 in V0.
 pose proof (proj2 (rows_still _ _ _ _ _ _ _ _ _ g Wa)) as A3.
 fold dn rn P in Lk,Bot,Clk.
 set (l0:=rU 0 m) in *.
 assert (Cn:forall q, cnt l0 q=4^m*q) by (intro q;unfold l0;apply rows_cnt).
 assert (RA2:RegA (dP d2)) by exact (proj1 (proj2 R)).
 remember (4^m) as q4 eqn:Eq4.
 set (ht:=3*q4-3+q4) in *.
 assert (Lk3:linked (moved l0 1) P (rowIn dn rn) 1 3).
 { apply (linked_moved l0 P (rowIn dn rn) 0 1 3).
   exact (linked_less _ _ _ _ 10 4 ltac:(clear;lia) Lk). }
 assert (Bot3:botP (moved l0 1) P=Pnx (dP d2)) by (rewrite botP_moved;exact Bot).
 pose proof (botU_moved l0 0 1) as BU1. change (0+1) with 1 in BU1.
 assert (Ein3:forall i, i<cnt (moved l0 1) 3 ->
   botF (moved l0 1) (rowIn dn rn) (botU (moved l0 1) 1+i)=childClock d2 (amK ka) (ht+i)).
 { intros i Hi. rewrite cnt_moved,Cn in Hi. rewrite botF_moved,BU1,Cn.
   replace (botU l0 0+q4*1+i) with (botU l0 0+(q4+i)) by (clear - l0;lia). rewrite Clk. f_equal. unfold ht. clear;lia. }
 assert (L3:lin3i27_life.lineOK n d2 W U K ht (cnt (moved l0 1) 3)).
 { rewrite cnt_moved,Cn. split;[exact K7|]. split;[intros Q0 HQ;apply Room;(clear - HQ Pm ht;lia)|].
   split;[refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;(clear - E E2 Pm ht;lia)|].
   split;[exact EP2|]. split;[exact R|]. (clear - HK HU Pm ht; lia). }
 destruct (lin3i27_life.irr_stackD n d2 W U K FbN _ (moved l0 1) P (rowIn dn rn) 1 ht 3 z y1 (fresh tok) true E g true E g s mid
   L3 Rd O St Lk3 Bot3 Ein3 A3 Res Far) as (w & y2 & c1 & Run1 & Far1 & O1 & St1 & Rd1 & _ & _).
 rewrite cnt_moved,Cn in Far1,O1,Rd1. rewrite moved_moved in St1. change (1+3) with 4 in St1.
 set (h3:=ht+q4*3) in *.
 assert (ED3:2*S (thirdDate ht)+2+8*(q4*3)=2*S (thirdDate h3)+2) by (unfold h3,thirdDate;(clear - ht;lia)).
 rewrite ED3 in Far1,Rd1.
 assert (Lk1:linked (moved l0 4) P (rowIn dn rn) 4 1).
 { apply (linked_moved l0 P (rowIn dn rn) 0 4 1).
   exact (linked_less _ _ _ _ 10 5 ltac:(clear;lia) Lk). }
 rewrite Z0 in St1.
 destruct (tok_stack (moved l0 4) true E g P (rowIn dn rn) 4 (S (Pnx P)) y2 [lvOf P s0] _ Lk1 St1 V0)
   as (s1 & wf1 & A4 & V4 & St4).
 pose proof (botU_moved l0 0 4) as BU4. change (0+4) with 4 in BU4.
 rewrite botP_moved,Bot,botF_moved,BU4,cnt_moved,!Cn in A4,V4.
 set (c1n:=q4*1-1) in *. assert (Ec:q4=S c1n) by (unfold c1n;(clear - E E2 Pm; lia)). clearbody c1n.
 assert (Ein4:forall i, i<=c1n -> botF l0 (rowIn dn rn) (botU l0 0+q4*4+i)=childClock d2 (amK ka) (h3+i)).
 { intros i Hi. replace (botU l0 0+q4*4+i) with (botU l0 0+(q4*4+i)) by (clear - l0;lia). rewrite Clk.
   f_equal. unfold h3,ht. clear;lia. }
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) c1n _ h3 _ _ _ _ _ _ _ _
   (fun i Hi=>Ein4 i ltac:(clear - Hi;lia)) A4) as A4'.
 rewrite (Ein4 c1n (le_n _)) in V4.
 destruct (lin3h52_tower.tower_runG n FbN _ d2 W U K h3 c1n w y2 true E g true E g s1 c1 K7
   ltac:(intros _;apply Room;unfold thirdDate,h3,ht;(clear - E E2 Ec Eq4; lia))
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate,h3,ht;(clear - Ec; lia))
   Rd1 EP2 R ltac:(unfold h3,ht;(clear - Ec HU ht; lia)) ltac:(unfold h3,ht;(clear - Ec HK ht; lia)) O1 A4' Res Far1)
   as (w2 & c2 & Run2 & Far2 & O2 & Rd2 & _ & _).
 set (h4:=h3+c1n) in *.
 assert (ED4:2*S (thirdDate h3)+2+8*c1n=2*S (thirdDate h4)+2) by (unfold h4,thirdDate;(clear - h3;lia)).
 rewrite ED4 in Far2,Rd2.
 destruct (one_tail d2 (amK ka) h4 w2 s1 (S (Pnx P)) wf1 true E g RA2
   (lin3h53_stack.rect_paidN d2 W (amF ka) U K (S h4) R ltac:(unfold h4,h3,ht;(clear - Ec HU ht; lia)) ltac:(unfold h4,h3,ht;(clear - Ec HK ht; lia)))
   O2 V4) as (s2 & wf2 & A5 & V5 & _ & O5).
 rewrite EP2 in A5,V5.
 set (D4:=2*S (thirdDate h4)+2) in *.
 assert (Eamt:forall i, i<=3 -> rowIn d2 (amK ka) (thirdDate h4+i)=@lin3h52_chain.amtD true ka (D4+2*i)).
 { intros i Hi. rewrite (lin3i32_exit.two_amount ka d2 W U K (thirdDate h4+i) R ltac:(unfold thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 HU Hi h3 h4 ht; lia))).
   f_equal. unfold D4,thirdDate. clear - h4;lia. }
 destruct (lin3h52_chain.root_runG n FbN _ 3 (rowIn d2 (amK ka)) (thirdDate h4) D4 true E g w2 true E g s2 c2
   K7 ltac:(intros _;apply Room;unfold D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4 ht; lia)) ltac:(unfold D4;(clear - D4 E E2 ED4 Ec Eq4 h3 h4; lia))
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4; lia))
   Rd2 (fun i Hi=>Eamt i ltac:((clear - Hi; lia))) A5 Res Far2) as (c3 & Run3 & Far3 & Rd3 & _ & _).
 set (D5:=D4+2*3) in *.
 rewrite (Eamt 3 (le_n _)) in V5. fold D5 in V5. rewrite (@lin3h52_chain.amtD_eq true) in V5.
 destruct (@lin3i32_root.tok_root true ka D5 _ (S (Pnx P)) s2 wf2 ltac:((clear - K7; lia))
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold D5,D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4; lia))
   Rd3 V5) as (V6 & Bl & Rd6).
 destruct V6 as (d & ds & row & ss & Ed & Sh & Ej & Ez & Ew).
 rewrite (@lin3h52_chain.rowD_eq true) in Far3. rewrite Ez in Far3.
 rewrite (lin3h52_chain.due_lineT ka) in Sh,Ew.
 set (Q5:=2*D5+3) in *.
 assert (Sh':shortPath d ds row ss (balanceAt ka (17+8*Q5) (2+2*Q5))) by exact Sh.
 assert (Ew':forall a, zoneT (d::ds) (cleared (d::ds) (row::ss) (balanceAt ka (17+8*Q5) (2+2*Q5)) a) []=
   @lin3h15_e505_step.line true ka (2*(D5+2)) (startRow (D5+2) (@lin3h17_e512_turn.refund true ka D5)) (wf2 a))
   by (intro a;symmetry;exact (Ew a)).
 pose proof (fail_shortK n FbN Q5 d ds row ss c3 (E-2) g v r0 X kd hd bb st) as FS.
 cbv zeta in FS. rewrite Ej in FS. rewrite <-Ef in FS. rewrite <-E2 in FS.
 assert (Band:(2*p4 (E-2)<=Z.of_nat g /\ Z.of_nat g<p4 (z3 (S (Pnx P)) (E-2)))%Z).
 { split.
   - pose proof (lin3h12_route.four_le (E-2) E ltac:((clear - D4 E E2 ED4 Ec Eq4 h3 h4; lia))). pose proof (lin3e508_dist.quad_pos E). (clear - D4 E E2 ED4 Ec Eq4 H Res h3 h4; lia).
   - replace (z3 (S (Pnx P)) (E-2)) with (f-3) by (rewrite Ef;(clear - D4 E E2 ED4 Ec Eq4 P h3 h4; lia)). exact Top. }
 destruct (FS Ed Sc K5 Band
   ltac:(apply Room;unfold Q5,D5,D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4; lia)) Sh' Mg Kn Far3)
   as (sk & pk & tt & a & c4 & A2 & Bt & Run4 & FK & KC).
 rewrite (Ew' a) in FK. replace (S Q5) with (2*(D5+2)) in FK by (unfold Q5;(clear - D5; lia)).
 pose proof (Bl a true 0 0) as B3.
 pose proof (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0
   (lin3h52_chain.actions_extD _ _ (fun J=>lineT ka J) _ _ _ _ _ _ _ _ _ _
      (fun i _=>lin3h52_chain.due_lineT ka i) B3)) as B3'.
 destruct (lin3h61_kind.near_kind n FbN sk pk (2*(D5+2)) 3 true 0 _ true _ c4
   ltac:(change (lin3e368_origin.origin true) with 1;(clear - D4 D5; lia))
   ltac:(apply Room;unfold D5,D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4 ht; lia)) B3' FK) as (c5 & Run5 & FK5).
 exists c5. split.
 { apply (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run1 (evstep_trans _ _ _ _ Run2 Run3))).
   exact (progress_evstep_trans _ _ _ _ Run4 Run5). }
 assert (EDf:2*S (thirdDate (8*q4-3))+2=D5+2) by (unfold D5,D4,thirdDate,h4,h3,ht;(clear - D4 E E2 ED4 Ec Eq4 h3 h4 ht; lia)).
 assert (Ehf:8*q4-3=S h4) by (unfold h4,h3,ht;(clear - D4 D5 E E2 EDf Ec Eq4 h3 h4 ht; lia)).
 set (wt:=[lvOf P (empty_row dn (rowIn dn rn 4) s0 a)]).
 exists sk,pk,tt,a. exists (wf2 a). exists (wf1 a). exists wt. cbv zeta. rewrite <-Eq4. rewrite EDf.
 split.
 { unfold lin3h52_chain.rowD. replace (D5+2-2) with D5 by (clear - D4 D5 E E2 ED3 ED4 EDf Ec Ehf Eq4 h3 h4 ht; lia).
   replace (2*(D5+2)+3) with (2*D5+7) in FK5 by (clear - D5; lia). replace (2*(D5+2)+3) with (2*D5+7) by (clear - D5; lia). exact FK5. }
 split;[exact KC|]. split;[exact A2|]. split;[exact Bt|].
 split;[rewrite Ehf;exact (O5 a)|].
 split.
 { pose proof (St4 a) as S5. rewrite moved_moved in S5. exact S5. }
 split.
 - assert (O2':observed P (rowIn dn rn 4) s wt).
   { rewrite Z0. eapply keeping;[reflexivity|exact (proj1 Qs)]. }
   assert (Tt:v+f<=tt).
   { destruct KC as [(_ & _ & H1 & H2)|[(_ & _ & H1 & H2)|(_ & _ & H1 & H2)]];(first [clear - D4 D5 E E2 ED4 EDf Ec Ehf Eq4 H1 H2 f h3 h4 ht; lia | clear - D4 D5 E E2 ED4 EDf Ec Ehf Eq4 H2 f h3 h4 ht; lia | clear - D4 D5 ED4 EDf Ec Ehf Eq4 H2 f h3 h4 ht; lia | lia]). }
   assert (Hs:stocked P (dM dn) wt).
   { pose proof (fresh_stock P (dM dn) (N.to_nat a) (tt-1) RA (max_width dn (proj1 (proj1 LA)))
       ltac:(rewrite Ef in Tt;unfold z3,Pnx in Tt;(clear - D4 D5 E E2 ED4 EDf Ec Ehf Eq4 P Tt U5 h3 h4 ht; lia))
       ltac:(replace (S (tt-1)) with tt by (rewrite Ef in Tt;unfold z3 in Tt;(clear - D4 D5 E E2 ED4 EDf Ec Ehf Eq4 P Tt h3 h4 ht; lia));(clear - Bt; lia))) as FS2.
     unfold stocked,wt,empty_row. rewrite visible_row.
     change (B0of P (dM dn)<=Z.of_N (a-2))%Z.
     change (B0of P (dM dn)<=Z.of_N (N.of_nat (N.to_nat a-2)))%Z in FS2. (clear - FS2 P dn; lia). }
   pose proof (hold_row dn rn 4 s wt (proj1 (proj2 (proj1 (proj1 LA)))) J O2' Hs) as P5.
   split;[exact P5|]. split;[|reflexivity].
   apply (row_clock _ _ _ _ _ P5). eexists. unfold wt,empty_row. rewrite visible_row. reflexivity.
 - replace (D5+2-2) with D5 by (clear - D4 D5 E E2 ED3 ED4 EDf Ec Ehf Eq4 h3 h4 ht; lia). exact Rd6.
Qed.
Theorem irr_fail_credit FbN m res fc g (mid:Q*tape) v r0 X kd hd bb st :
 let E:=farE e C (S (S m)) in let f:=farX e C (S (S m)) in
 lin3i27_life.lineOK n d2 W U K (3*4^m-3+4^m) (4*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m -> S m+5<=5*P0K ka ->
 scales5 f v -> creditAt res e fc -> E+3<=res ->
 (Z.of_nat fc-32*p4 E<=Z.of_nat g)%Z -> g<=fc -> (Z.of_nat fc<p4 (f-3))%Z ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 irrTouched n d2 dsc FbN (lin3f07_parent.endTail st) m g mid ->
 exists dst, mid -[tm]->+ dst /\ irrFailed FbN m kd (2+v+f) dst.
Proof.
 intros E f L T HJ K5 Cr Band Lo Hi Top Mg Kn G.
 pose proof (lin3i25_sizes.exit_ten n) as E10.
 assert (EL0:e+9<=E).
 { unfold E. rewrite (farE_step e C (S m) ltac:(lia)). pose proof (farE_low e C (S m)). lia. }
 pose proof (lin3h12_join.credit_reserve res e (S E) fc ltac:(lia) ltac:(lia) Cr) as Rv.
 rewrite fourS in Rv. unfold E,f in *.
 exact (irr_fail FbN m g mid v r0 X kd hd bb st L T HJ K5 ltac:(lia) ltac:(lia) Mg Kn G).
Qed.
Theorem irr_to_fail FbN res fc m0 y (mid:Q*tape) v r0 X kd hd bb st :
 let M:=ka-6 in let f:=farX e C (ka-4) in
 7<=ka -> m0<=M ->
 (forall j, m0<=j<M -> lin3i27_life.lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ lin3ex6u_c_i27_grow.towerOK n d2 dsc j) ->
 lin3i27_life.lineOK n d2 W U K (3*4^M-3) (5*4^M) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc M -> ka<=5*P0K ka ->
 creditAt res e fc -> irrBand n res -> (Z.of_nat fc<p4 (f-3))%Z -> scales5 f v ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 gapOK n fc m0 y ->
 irrGrown n d2 dsc FbN (lin3f07_parent.endTail st) m0 y mid ->
 exists dst, mid -[tm]->+ dst /\ irrFailed FbN M kd (2+v+f) dst.
Proof.
 intros M f K9 HM H LM TM HP Cr Band Top K5 Mg Kn GO G.
 destruct LM as (K7 & Room & Lim & EP2 & R & HU & HK).
 assert (K6:4<=ka) by lia.
 assert (EM:ka-4=S (S M)) by (unfold M;lia).
 assert (L1:lin3i27_life.lineOK n d2 W U K (3*4^M-3) (4^M)).
 { split;[exact K7|]. split;[intros Q0 HQ;apply Room;lia|].
   split;[refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;lia|].
   split;[exact EP2|]. split;[exact R|]. lia. }
 assert (L2:lin3i27_life.lineOK n d2 W U K (3*4^M-3+4^M) (4*4^M)).
 { split;[exact K7|]. split;[intros Q0 HQ;apply Room;unfold thirdDate in *;lia|].
   split;[refine (@lin3h17_e546_cut.prior_limit true ka _ _ K6 _ Lim);unfold thirdDate;lia|].
   split;[exact EP2|]. split;[exact R|]. lia. }
 destruct (lin3ex6u_c_x06_w_i27_grow.irr_growth n d2 W U K dsc FbN _ res fc m0 y mid K9 HM H L1 TM HP Cr Band GO G)
   as (g & c1 & Run1 & G1 & Lo & Hi).
 unfold irrBand in Band. unfold f in *. rewrite EM in Band,Lo,Top,K5 |- *.
 destruct (irr_fail_credit FbN M res fc g c1 v r0 X kd hd bb st L2 TM ltac:(unfold M;lia) K5 Cr Band Lo Hi Top
   Mg Kn G1) as (dst & Run2 & F2).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|exact F2].
Qed.
End Fail.
End lin3i32_exit.

Module lin3i33_row.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e41_tow lin3e281_clear lin3e526_scan lin3e288_reserve lin3e537_cross lin3e271_full lin3e20_zone lin3e34_tr
 lin3e525_tick lin3h28_place lin3e297_interval lin3e297_threshold lin3e216_room lin3e214_end lin3e213_train lin3e230_cost lin3e227_upper lin3e257_div
 lin3e42_fast lin3e583_block lin3e583_lift lin3e570_row lin3e570_slots lin3e570_lift lin3e566_core lin3e572_short lin3e551_read lin3e558_quiet lin3e552_scan
 lin3e227_room lin3e288_class lin3i32_tok.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation seedRoom := lin3e261_birth.seedRoom.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation routeGate := lin3e583_lift.routeGate.
Local Notation routePaid := lin3e583_block.routePaid.
Lemma long_gate d r (G:N) :
 let P:=dP d in let C:=Pnx P in
 RegA P -> routePaid d r 0 -> (tollL C+4100+9*p4 (S C)<=Z.of_N G)%Z ->
 routeGate d r 5 G /\ (4100<=sentAt d r 5 G-tollL C)%Z /\
 (Z.of_N G-9*p4 (S C)<=sentAt d r 5 G<=Z.of_N G+p4 P)%Z.
Proof.
 intros P C R [F L] HG.
 destruct (price_cap d r 5 (F 5 ltac:(unfold localDate;lia))) as [X U].
 destruct (price_cap d r 6 (F 6 ltac:(unfold localDate;lia))) as [W J].
 pose proof (lin3e297_saved.saved_bounds P G (rowPrice d r 5) (rowPrice d r 6) R X W J) as M.
 pose proof (lin3e274_return.next_scale P) as E. fold C in E.
 pose proof (lin3e297_interval.bill_interval P (rowPrice d r 8) (feeAt d r 5) R (proj1 L) (proj1 (proj2 L))) as Bi.
 fold C in Bi. rewrite p4plus in M. rewrite <-p4_eq in U.
 fold P in U.
 pose proof (proj2 (costs_positive C (proj2 (proj2 R)))) as TC.
 change (localDate 0) with 5 in L. change (5+3) with 8 in L.
 assert (ES:sentAt d r 5 G=(thirdGap P (save P G (rowPrice d r 5) (rowPrice d r 6))-
    lin3e257_div.bill P (rowPrice d r 8) (feeAt d r 5)/15)%Z) by reflexivity.
 split;[|rewrite ES;lia].
 split;[exact F|]. split;[exact L|]. change (0<=thirdGap P (save P G (rowPrice d r 5) (rowPrice d r 6)))%Z. lia.
Qed.
Lemma long_seed (f:ldat) (u:Z) (t:nat) :
 RegA (dP f) -> LvD f -> dP f+dP f+7<=t -> (p4 t<=3*(u-tollL (dP f)))%Z -> seedRoom f u.
Proof.
 intros R D Ht Hu.
 destruct (lin3h28_place.long_ready (dP f) (dM f) t (u-tollL (dP f)) R (max_width f D) Ht Hu) as [A B].
 pose proof (proj2 (costs_positive (dP f) (proj1 R))). split;lia.
Qed.
Import lin3e20_zone lin3h22_values.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation present := lin3e570_row.present.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation readyPair := lin3e619_place.readyPair.
Local Notation savedWord := lin3e619_balance.savedWord.
Section Merged.
Variables (f:ldat) (W:Z) (x:nat->Z) (U K:nat).
Hypothesis R : lin3x17_row.rowRect f W x U K.
Hypothesis HU : 9<=U.
Hypothesis HK : 4<=K.
Local Notation P := (dP f).
Local Notation r := (x 0).
Local Notation g := (rowIn f r).
Definition pairRow (u:Z) : lst :=
 ([g 1],sixGap P,Some (lin3e271_full.train_cost P (g 0) (g 1)),Some (savedWord P (g 0) u)).
Theorem merged_ready (u:Z) (t:nat) :
 5<=P -> P+P+7<=t -> t+3<=Pnx P -> (p4 t<=3*(u-tollL P))%Z -> (u-tollL P<=96*p4 t)%Z ->
 seedRoom f u /\ loneAdmission f (g 0) /\ budgeted f (g 1) [] /\
 readyPair P (g 0) (g 1) u=[lvOf P (pairRow u)] /\
 present f r 2 (readyPair P (g 0) (g 1) u) /\ scanned f (g 2) [g 1] /\
 exitTok P (g 2) (S (Pnx P)) (readyPair P (g 0) (g 1) u)
   (fun a=>[lvOf P (empty_row f (g 2) (pairRow u) a)]).
Proof.
 intros P5 T1 T2 Lo Hi.
 pose proof (proj1 (proj2 R)) as HR.
 pose proof (long_seed f u t HR (proj1 R) T1 Lo) as Sd.
 assert (F:forall h,h<3 -> rowFund f r h).
 { intros h H. apply (lin3ex6u_c_h50_bridge.rect_fund f W x U K R h ltac:(lia)).
   apply Nat.Div0.div_le_upper_bound;lia. }
 destruct (lin3e689_arm.first_arm f r u HR (lin3ex6u_c_h50_bridge.rect_capital f W x U K R)
    Sd F (lin3ex6u_c_h50_bridge.rect_initial f W x U K R _)) as [Arm Hit].
 pose proof Arm as (_ & _ & LA & B1 & S0 & Eq & Ro).
 split;[exact Sd|]. split;[exact LA|]. split;[exact B1|]. split;[reflexivity|].
 split;[exact (lin3e638_slots.armed_present f r u _ Arm)|]. split;[exact S0|].
 refine (tok_top f (g 2) [g 1] (rowPrice f r 2) (lin3e271_full.train_cost P (g 0) (g 1))
    (savedWord P (g 0) u) P5 S0 Eq
    (proj2 (lin3e619_place.arm_pair _ _ _ _ Sd LA B1))
    (proj2 (lin3e619_guard.pair_route _ _ _ _ HR LA B1) Ro) _ _).
 - rewrite (lin3e619_guard.pair_hit _ _ _ _ HR LA B1). exact Hit.
 - destruct (lin3e537_cross.lone_range f _ LA) as (_ & X0 & X4).
   destruct (lin3h28_place.row_exit_gap P t (g 0) (N.to_nat (Z.to_N (u-tollL P))) HR X0 X4
      (conj T1 T2) ltac:(rewrite N_nat_Z;lia) ltac:(rewrite N_nat_Z;lia)) as [Th Sh].
   unfold savedWord,lin3e41_cyc.gBS. unfold lin3e274_gap.savedGap in Th,Sh. rewrite !N_nat_Z in Th,Sh.
   exact (conj (Z.lt_le_incl _ _ Th) Sh).
Qed.
Theorem merged_paid (u:Z) (pk:nat) (a:N) :
 present f r 2 (readyPair P (g 0) (g 1) u) -> scanned f (g 2) [g 1] ->
 payBand pk (S (Pnx P)) (N.to_nat (a-2)) ->
 emptySlots f r 3 (N.of_nat (N.to_nat (a-2))) [lvOf P (empty_row f (g 2) (pairRow u) a)] [].
Proof.
 intros Pr S0 [Y _].
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 set (wt:=[lvOf P (empty_row f (g 2) (pairRow u) a)]).
 assert (O:observed P (g 2) (readyPair P (g 0) (g 1) u) wt).
 { unfold readyPair. eapply keeping;[reflexivity|exact (proj1 S0)]. }
 assert (Hs:stocked P (dM f) wt).
 { unfold stocked,wt,empty_row. rewrite visible_row.
   change (B0of P (dM f)<=Z.of_N (a-2))%Z.
   apply large_B0;[exact HR|exact (max_width f HD)|].
   pose proof (lin3e274_return.next_scale P).
   pose proof (compare_p4 (S (Pnx P)) (pk+S (Pnx P)) ltac:(lia)).
   pose proof (four_pos P). rewrite N_nat_Z in Y. nia. }
 pose proof (hold_row f r 2 _ wt ltac:(lia) Pr O Hs) as P3.
 rewrite N2Nat.id.
 split;[exact P3|]. split;[|reflexivity].
 apply (row_clock _ _ _ _ _ P3). eexists. unfold wt,empty_row. rewrite visible_row. reflexivity.
Qed.
End Merged.
End lin3i33_row.

Module lin3i32_kind.
Import Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3h05_origin lin3h12_route lin3e41_tow lin3h14_open lin3e20_zone lin3e223_place lin3h17_e512_turn
 lin3h17_e546_gate lin3h22_values lin3e42_fast lin3e570_row lin3e570_chain lin3e570_ready lin3e565_seed lin3h50_lift lin3h53_stack.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Local Notation farK := lin3h61_kind.farK.
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Opaque lin3h22_values.amountAt.
Section Kind.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat).
Local Notation ka := (level n).
Theorem root_runK FbN sk pk q (fn:nat->Z) u D (a:bool) (p y:nat) z w (mid:Q*tape) :
 5<=ka -> roomAtO true n (2*D+3+4*q-1) -> 2<=D -> RLk ka (2*(D+2*q)+3) -> readyK ka D ->
 (forall i, i<q -> fn (u+i)=@lin3h52_chain.amtD true ka (D+2*i)) ->
 routeActionsD (Pnx (upperP ka)) fn u q a p y z a p y w ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists dst, mid -[tm]->* dst /\ farK n FbN sk pk (2*(D+2*q)+3) (rowK ka (D+2*q) w) dst /\ readyK ka (D+2*q).
Proof.
 intros K7 Room D2 L Y E T FK.
 destruct (@lin3h52_chain.root_chainD true ka q D u fn a p y z a p y w ltac:(lia)
   D2 L Y E T) as (A & Y2).
 pose proof (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0
   (lin3h52_chain.actions_extD _ _ (fun J=>lineT ka J) _ _ _ _ _ _ _ _ _ _
      (fun i _=>lin3h52_chain.due_lineT ka i) A)) as B.
 destruct (lin3h61_kind.near_kind n FbN sk pk (2*D+3) (4*q) true 0 _ true _ mid
   ltac:(change (lin3e368_origin.origin true) with 1;lia) Room B FK) as (dst & Run & FK2).
 exists dst. split;[exact Run|]. replace (2*D+3+4*q) with (2*(D+2*q)+3) in FK2 by lia.
 exact (conj FK2 Y2).
Qed.
Theorem tower_runK FbN sk pk h q z t v (a:bool) (p y:nat) (mid:Q*tape) :
 let D:=2*S (thirdDate h)+2 in
 5<=ka -> roomAtO true n (2*D+3+16*q-1) -> RLk ka (2*(D+8*q)+3) -> readyK ka D ->
 dP d2=Pnx (upperP ka) -> rowRect d2 W (amF ka) U K -> 8+4*(h+q)<=U -> 4+2*(h+q)<=K ->
 overRow d2 (amK ka) h z t ->
 routeActionsD (Pnx (dP d2)) (childClock d2 (amK ka)) h q a p y t a p y v ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists w dst, mid -[tm]->* dst /\ farK n FbN sk pk (2*(D+8*q)+3) (rowK ka (D+8*q) w) dst /\
  overRow d2 (amK ka) (h+q) w v /\ readyK ka (D+8*q).
Proof.
 intros D K7 Room L Y EP R HU HK O T FK.
 assert (RA:RegA (dP d2)) by exact (proj1 (proj2 R)).
 destruct (lin3h50_lift.route_chainD d2 (amK ka) h q z t a p y a p y v RA
   (lin3h53_stack.rect_paidN d2 W (amF ka) U K (h+q) R ltac:(lia) ltac:(lia)) O T) as (w & A & O').
 rewrite EP in A.
 assert (E:forall i, i<4*q -> rowIn d2 (amK ka) (thirdDate h+i)=@lin3h52_chain.amtD true ka (D+2*i)).
 { intros i Hi. rewrite (lin3i32_exit.two_amount ka d2 W U K (thirdDate h+i) R ltac:(unfold thirdDate;lia)).
   f_equal. unfold D,thirdDate. lia. }
 destruct (root_runK FbN sk pk (4*q) (rowIn d2 (amK ka)) (thirdDate h) D a p y z w mid K7
   ltac:(replace (2*D+3+4*(4*q)-1) with (2*D+3+16*q-1) by lia;exact Room) ltac:(unfold D;lia)
   ltac:(replace (2*(D+2*(4*q))+3) with (2*(D+8*q)+3) by lia;exact L) Y E A FK) as (dst & Run & FK2 & Y2).
 replace (D+2*(4*q)) with (D+8*q) in FK2,Y2 by lia.
 exists w,dst. exact (conj Run (conj FK2 (conj O' Y2))).
Qed.
Theorem irr_stackK {spare} FbN sk pk (l:rowsT) P0 f0 u0 h q z y0 t v (a:bool) (p y:nat) (mid:Q*tape) :
 let N:=cnt l q in let D:=2*S (thirdDate h)+2 in
 lin3i27_life.lineRoom spare n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linked l P0 f0 u0 q ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 routeActionsD P0 f0 u0 q a p y t a p y v ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists w y1 (dst:Q*tape), mid -[tm]->* dst /\
  farK n FbN sk pk (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l q) y1 v /\ readyK ka (D+8*N).
Proof.
 intros N D (K7 & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein T FK.
 destruct (stack_chainD l P0 f0 u0 q y0 t a p y a p y v Lk St T) as (y1 & A & St1).
 rewrite EP in A. fold N in A.
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) N _ h _ _ _ _ _ _ _ _ Ein A) as A'.
 destruct (tower_runK FbN sk pk h N z y0 y1 a p y mid K7 ltac:(apply Room;lia) Lim Y EP2 R
   ltac:(lia) ltac:(lia) O A' FK) as (w & dst & Run & FK2 & O2 & Y2).
 exists w,y1,dst. exact (conj Run (conj FK2 (conj O2 (conj St1 Y2)))).
Qed.
End Kind.
End lin3i32_kind.

Module lin3c5_exit.
(* The contact of a single row below the second row, with a reading rho < 4 at the exit. *)
Import Individual62.
Section Contact.
Import lin3r_rules lin3e93_sweep lin3e20_zone lin3e221_loop lin3e34_tr lin3e41_tow lin3e42_fast lin3e227_relay.
Local Open Scope nat_scope.
Local Notation shortPath := lin3e526_stop.shortPath.
Local Notation leafReading := lin3e626_leaf.leafReading.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation overRow := lin3e570_chain.overRow.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Local Notation farK := lin3h61_kind.farK.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Notation directGuard := lin3e626_direct.directGuard.
Local Notation exitTok := lin3i32_tok.exitTok.
Theorem exit_row n d2 W U K FbN sk pk h z y0 wf Pc (mid:Q*tape) :
 let ka:=level n in let D:=2*S (thirdDate h)+2 in let q:=S (Pnx Pc) in
 lin3i27_life.lineOK n d2 W U K h 1 -> readyK ka D -> overRow d2 (amK ka) h z y0 ->
 exitTok (Pnx (dP d2)) (childClock d2 (amK ka) h) q y0 wf -> RegA Pc -> directGuard sk pk q ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists rho (a:BinNums.N) w (dst:Q*tape), rho<4 /\
  (2<=a)%N /\ payBand pk q (N.to_nat (a-2)) /\ mid -[tm]->+ dst /\
  farK n FbN (nextKind sk rho) (nextSize sk pk q rho) (2*(D+8)+3) (rowK ka (D+8) w) dst /\
  overRow d2 (amK ka) (S h) w (wf a) /\ readyK ka (D+8).
Proof.
 intros ka D q (K5 & Room & Lim & EP2 & R & HU & HK) Y O V RAc DG FK. subst ka.
 assert (RA2:RegA (dP d2)) by exact (proj1 (proj2 R)).
 assert (Dh:D=8*h+22) by (unfold D,thirdDate;clear;lia). assert (Th:thirdDate h=9+4*h) by reflexivity.
 destruct (lin3i32_tok.one_tail d2 (amK (level n)) h z y0 q wf true 0 0 RA2
   (lin3h53_stack.rect_paidN d2 W (amF (level n)) U K (S h) R ltac:(clear - HU;lia) ltac:(clear - HK;lia)) O V) as (s2 & wf2 & A5 & V5 & Tl & O5).
 rewrite EP2 in A5,V5.
 assert (Eamt:forall i, i<=3 -> rowIn d2 (amK (level n)) (thirdDate h+i)=@lin3h52_chain.amtD true (level n) (D+2*i)).
 { intros i Hi. rewrite (lin3i32_exit.two_amount (level n) d2 W U K (thirdDate h+i) R ltac:(rewrite Th;clear - Hi HU;lia)). f_equal. rewrite Dh,Th. clear. lia. }
 assert (Eamt3:forall i,i<3 -> rowIn d2 (amK (level n)) (thirdDate h+i)=@lin3h52_chain.amtD true (level n) (D+2*i)) by (intros i Hi;apply Eamt;clear - Hi;lia).
 assert (L4:forall Q,Q<=2*(D+8*1)+3 -> @lin3h17_e546_gate.rootLimit true (level n) Q).
 { intros Q HQ. exact (@lin3h17_e546_cut.prior_limit true (level n) _ _ ltac:(clear - K5;lia) HQ Lim). }
 destruct (lin3i32_kind.root_runK n FbN sk pk 3 (rowIn d2 (amK (level n))) (thirdDate h) D true 0 0 z s2 mid K5
   ltac:(apply Room;clear;lia) ltac:(rewrite Dh;clear;lia) ltac:(apply L4;clear;lia) Y Eamt3 A5 FK) as (c3 & Run3 & FK3 & Rd3).
 set (D5:=D+2*3) in *.
 rewrite (Eamt 3 (le_n _)) in V5. fold D5 in V5. rewrite (@lin3h52_chain.amtD_eq true) in V5.
 destruct (@lin3i32_root.tok_root true (level n) D5 _ q s2 wf2 ltac:(clear - K5;lia) ltac:(apply L4;unfold D5;clear;lia) Rd3 V5) as (V6 & Bl & Rd6).
 destruct V6 as (d & ds & row & ss & Ed & Sh & Ej & Ez & Ew).
 rewrite (@lin3h52_chain.rowD_eq true) in FK3.
 rewrite Ez in FK3. rewrite (lin3h52_chain.due_lineT (level n)) in Sh,Ew.
 set (Q5:=2*D5+3) in *.
 assert (Sh':shortPath d ds row ss (balanceAt (level n) (17+8*Q5) (2+2*Q5))) by exact Sh.
 assert (Ew':forall a, zoneT (d::ds) (lin3e281_clear.cleared (d::ds) (row::ss) (balanceAt (level n) (17+8*Q5) (2+2*Q5)) a) []=
   @lin3h15_e505_step.line true (level n) (2*(D5+2)) (lin3h16_e512_turn.startRow (D5+2) (@lin3h17_e512_turn.refund true (level n) D5)) (wf2 a))
   by (intro a;symmetry;exact (Ew a)).
 pose proof (lin3h61_kind.exit_kind n FbN Q5 d ds row ss c3 sk pk Pc) as XK.
 cbv zeta in XK. rewrite Ej in XK.
 destruct (XK Ed RAc eq_refl DG
   ltac:(apply Room;unfold Q5,D5;(clear;lia)) Sh' FK3) as (a & c4 & A2 & PB & Run4 & FK4).
 rewrite (Ew' a) in FK4. replace (S Q5) with (2*(D5+2)) in FK4 by (unfold Q5;(clear;lia)).
 pose proof (Bl a true 0 0) as B3.
 pose proof (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0
   (lin3h52_chain.actions_extD _ _ (fun J=>lin3h10_route.lineT (level n) J) _ _ _ _ _ _ _ _ _ _
      (fun i _=>lin3h52_chain.due_lineT (level n) i) B3)) as B3'.
 destruct (lin3h61_kind.near_kind n FbN _ _ (2*(D5+2)) 3 true 0 _ true _ c4
   ltac:(change (lin3e368_origin.origin true) with 1;(clear;lia))
   ltac:(apply Room;unfold D5;(clear;lia)) B3' FK4) as (c5 & Run5 & FK5).
 exists (bres (leafReading (d::ds) (row::ss) (balanceAt (level n) (17+8*Q5) (2+2*Q5)))),a,(wf2 a),c5. split.
 { match goal with |- bres ?x<4 => destruct (bres_spec x) as (dd & _ & Hb);exact Hb end. } split;[exact A2|]. split;[exact PB|]. split.
 { apply (evstep_progress_trans _ _ _ _ Run3). exact (progress_evstep_trans _ _ _ _ Run4 Run5). }
 assert (EDf:D+8=D5+2) by (unfold D5;clear;lia).
 rewrite EDf. split.
 { unfold lin3h52_chain.rowD. replace (D5+2-2) with D5 by (clear;lia).
   replace (2*(D5+2)+3) with (2*D5+7) in FK5 by (clear;lia). replace (2*(D5+2)+3) with (2*D5+7) by (clear;lia). exact FK5. }
 split;[exact (O5 a)|]. replace (D5+2-2) with D5 by (clear;lia). exact Rd6.
Qed.
End Contact.
End lin3c5_exit.

Module lin3i33_ten.
Import Znumtheory Zpow_facts lin3r_rules lin3e35_kap lin3e221_loop lin3e93_sweep lin3h12_route lin3e512_turn lin3h15_base lin3e41_tow lin3e281_clear
 lin3e526_scan lin3e537_cross lin3e20_zone lin3e223_place lin3e34_tr lin3h17_e512_turn lin3h17_e546_cut lin3e525_tick lin3h22_values lin3h28_place
 lin3e297_threshold lin3e299_loose lin3e214_end lin3e213_train lin3e227_upper lin3e38_sz lin3e42_fast lin3e583_block lin3e570_row lin3e570_slots lin3e570_lift
 lin3e570_chain lin3e570_block lin3e570_ready lin3e565_seed lin3h53_stack lin3h56_stack lin3i25_sizes.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation singleton := lin3e572_start.singleton.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Import lin3i27_grow lin3e572_start lin3i32_tok lin3i32_exit lin3i32_birth lin3i33_row.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Local Notation readyPair := lin3e619_place.readyPair.
Local Notation tollL := lin3e227_upper.tollL.
Local Opaque lin3h22_values.amountAt.
Section Ten.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Definition irrBornK (FbN:N) (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (c:Q*tape) : Prop :=
 let h:=3*4^m-3 in let D:=2*S (thirdDate h)+2 in let C1:=rowP C (S m) in
 exists sk pk tt (a:N) z y0 (u:Z),
  farK n FbN sk pk (2*D+3) (rowK ka D z) c /\ kindCase kd sk pk tt e1 /\
  (2<=a)%N /\ (p4 tt<=Z.of_N a<=64*p4 tt)%Z /\
  (Z.of_N (a-2)-9*p4 (S C1)<=u<=Z.of_N (a-2)+p4 (rowP C m))%Z /\
  overRow d2 (amK ka) h z y0 /\ stackOver (rU 0 m) y0 (singleton C1 u) /\ readyK ka D.
Definition irrArmed (FbN:N) (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (c:Q*tape) : Prop :=
 let h:=5*4^m-3 in let D:=2*S (thirdDate h)+2 in let C1:=rowP C (S m) in
 let f:=dsc m in let g:=rowIn f (bT m) in
 exists sk pk tt z y0 (u:Z),
  farK n FbN sk pk (2*D+3) (rowK ka D z) c /\ kindCase kd sk pk tt e1 /\
  (p4 tt<=3*(u-tollL C1) /\ u-tollL C1<=96*p4 tt)%Z /\
  overRow d2 (amK ka) h z y0 /\ stackOver (moved (rU 0 m) 2) y0 (readyPair C1 (g 0) (g 1) u) /\ readyK ka D.
Definition irrOverWord (FbN:N) (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (c:Q*tape) : Prop :=
 let h:=6*4^m-3 in let D:=2*S (thirdDate h)+2 in let C2:=rowP C (S (S m)) in
 exists sk pk tt rho v z y0 w,
  kindCase kd sk pk tt e1 /\ rho<4 /\ payBand pk (S C2) v /\
  farK n FbN (nextKind sk rho) (nextSize sk pk (S C2) rho) (2*D+3) (rowK ka D z) c /\
  overRow d2 (amK ka) h z y0 /\ stackOver (moved (rU 0 m) 3) y0 w /\
  emptySlots (dsc m) (bT m) 3 (N.of_nat v) w [] /\ readyK ka D.
End Ten.
Import lin3h12_route lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation present := lin3e570_row.present.
Local Notation seedRoom := lin3e261_birth.seedRoom.
Section Ten.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Local Notation C := (Pnx (upperP (level n))).
Local Notation bT := (baseT n d2 dsc).
Definition towerTen (m:nat) : Prop :=
 lin3ex6u_c_i27_grow.towerOK n d2 dsc m /\
 (forall y:Z, ((dlam (dsc m)*y+dkap (dsc m)) mod 4=3)%Z).
Lemma kind_three kd sk pk tt e1 : kindCase kd sk pk tt e1 ->
 ((sk=lin3e626_kind.PlainB /\ pk+2=e1) \/ (sk=lin3e626_kind.DeathTrain /\ pk+2=e1) \/
  (sk=lin3e626_kind.FrozenV /\ pk=e1)) /\ pk<=tt<=e1+1 /\ e1<=pk+2 /\ pk<=e1.
Proof.
 intros [(_ & A & H1 & H2)|[(_ & A & H1 & H2)|(_ & A & H1 & H2)]].
 - split;[left;exact (conj A H1)|lia].
 - split;[right;left;exact (conj A H1)|lia].
 - split;[right;right;exact (conj A H1)|lia].
Qed.
Lemma armed_facts m (u:Z) kd sk pk tt e1 :
 let f:=dsc m in let g:=rowIn f (bT m) in let P:=dP f in
 towerTen m -> 2*rowP C (S m)+9<=e1 -> e1+5<=rowP C (S (S m)) ->
 kindCase kd sk pk tt e1 -> (p4 tt<=3*(u-tollL P) /\ u-tollL P<=96*p4 tt)%Z ->
 RegA P /\ P=rowP C (S m) /\ 22<=e1 /\ e1+5<=Pnx P /\
 seedRoom f u /\ loneAdmission f (g 0) /\ budgeted f (g 1) [] /\
 present f (bT m) 2 (readyPair P (g 0) (g 1) u) /\ scanned f (g 2) [g 1] /\
 exitTok P (g 2) (S (Pnx P)) (readyPair P (g 0) (g 1) u)
   (fun a=>[lvOf P (empty_row f (g 2) (lin3i33_row.pairRow f (childClock (lowD d2 dsc m) (lowR n d2 dsc m)) u) a)]).
Proof.
 intros f g P. subst P g f. intros [(Top & _ & _ & _ & Wf & Uf & Kf & Rf & HUf & HKf) _] He1 He2 KC [Lo Hi].
 assert (EC1:dP (dsc m)=rowP C (S m)) by exact Top.
 change (rowP C (S (S m))) with (Pnx (rowP C (S m))) in He2.
 assert (E8:8<=rowP C (S m)) by (change (rowP C (S m)) with (Pnx (rowP C m));unfold Pnx;lia).
 rewrite <-EC1 in He1,He2,E8.
 destruct (kind_three _ _ _ _ _ KC) as (_ & Ht & Hp & _).
 pose proof Rf as (_ & HR & _).
 destruct (lin3i33_row.merged_ready (dsc m) Wf (childClock (lowD d2 dsc m) (lowR n d2 dsc m)) Uf Kf Rf HUf HKf u tt ltac:(lia)
   ltac:(lia) ltac:(lia) Lo Hi) as (Sd & LA & B1 & _ & Pr & S0 & XT).
 split;[exact HR|]. split;[exact EC1|]. split;[lia|]. split;[exact He2|].
 rewrite (baseT_low n d2 dsc m). exact (conj Sd (conj LA (conj B1 (conj Pr (conj S0 XT))))).
Qed.
End Ten.
Import lin3h12_route lin3e512_turn lin3e20_zone lin3h17_e512_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation directGuard := lin3e626_direct.directGuard.
Local Notation merged := lin3e614_seed.merged.
Lemma line_less n d2 W U K s t h N h' N' : h<=h' -> h'+N'<=h+N /\ h'+N'+t<=h+N+s ->
 lin3i27_life.lineRoom s n d2 W U K h N -> lin3i27_life.lineRoom t n d2 W U K h' N'.
Proof.
 intros H1 H2 (K7 & Room & Lim & EP2 & R & HU & HK).
 split;[exact K7|]. split;[intros Q0 HQ;apply Room;unfold thirdDate in *;lia|].
 split;[refine (@lin3h17_e546_cut.prior_limit true (level n) _ _ ltac:(lia) _ Lim);unfold thirdDate;lia|].
 split;[exact EP2|]. split;[exact R|]. lia.
Qed.
Section Rho.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat).
Local Notation ka := (level n).
Theorem exit_rho FbN sk pk (l:rowsT) P0 f0 u0 h z y0 t wf Pc (mid:Q*tape) :
 let N:=cnt l 1 in let D:=2*S (thirdDate h)+2 in let q:=S (Pnx Pc) in
 lin3i27_life.lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linked l P0 f0 u0 1 ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 exitTok P0 (f0 u0) q t wf -> RegA Pc -> directGuard sk pk q ->
 farK n FbN sk pk (2*D+3) (rowK ka D z) mid ->
 exists rho (a:BinNums.N) w y1 (dst:Q*tape), rho<4 /\ (2<=a)%N /\ payBand pk q (N.to_nat (a-2)) /\ mid -[tm]->+ dst /\
  farK n FbN (nextKind sk rho) (nextSize sk pk q rho) (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l 1) y1 (wf a) /\ readyK ka (D+8*N).
Proof.
 intros N D q (K7 & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein V RAc DG FK.
 assert (K6:5<=ka) by lia.
 assert (RA2:RegA (dP d2)) by exact (proj1 (proj2 R)).
 destruct (tok_stack l true 0 0 P0 f0 u0 q y0 t wf Lk St V) as (s1 & wf1 & A4 & V4 & St4).
 pose proof (cnt_pos l 1 (le_n _)) as C1. fold N in C1,A4,V4.
 set (c1n:=N-1) in *. assert (Ec:N=S c1n) by (unfold c1n;lia). clearbody c1n.
 rewrite EP in A4,V4.
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) c1n _ h _ _ _ _ _ _ _ _
   (fun i Hi=>Ein i ltac:(lia)) A4) as A4'.
 rewrite (Ein c1n ltac:(lia)) in V4.
 destruct (lin3i32_kind.tower_runK n d2 W U K FbN sk pk h c1n z y0 s1 true 0 0 mid K7
   ltac:(apply Room;unfold D,thirdDate;(clear - Ec N;lia))
   ltac:(refine (@lin3h17_e546_cut.prior_limit true ka _ _ (PeanoNat.Nat.lt_le_incl 4 _ K6) _ Lim);unfold thirdDate;(clear - Ec N;lia))
   Y EP2 R ltac:(clear - Ec HU N;lia) ltac:(clear - Ec HK N;lia) O A4' FK) as (w2 & c2 & Run2 & FK2 & O2 & Rd2).
 set (h4:=h+c1n) in *.
 assert (ED4:2*S (thirdDate h)+2+8*c1n=2*S (thirdDate h4)+2) by (unfold h4,thirdDate;lia).
 rewrite ED4 in FK2,Rd2.
 assert (L1:lin3i27_life.lineOK n d2 W U K h4 1).
 { split;[lia|]. split;[intros Q HQ;apply Room;revert HQ;unfold h4,thirdDate;(clear - Ec;lia)|].
   split;[refine (@lin3h17_e546_cut.prior_limit true ka _ _ (PeanoNat.Nat.lt_le_incl 4 _ K6) _ Lim);unfold h4,thirdDate;(clear - Ec;lia)|].
   split;[exact EP2|]. split;[exact R|]. unfold h4. clear - Ec HU HK. lia. }
 destruct (lin3c5_exit.exit_row n d2 W U K FbN sk pk h4 w2 s1 wf1 Pc c2 L1 Rd2 O2 V4 RAc DG FK2)
   as (rho & a & w & dst & Hr & A2 & PB & Run & FK3 & O3 & Rd3).
 exists rho,a,w,(wf1 a),dst. split;[exact Hr|]. split;[exact A2|]. split;[exact PB|]. split;[exact (evstep_progress_trans _ _ _ _ Run2 Run)|].
 replace (D+8*N) with (2*S (thirdDate h4)+2+8) by (unfold D,h4,thirdDate;clear - Ec;lia). replace (h+N) with (S h4) by (unfold h4;clear - Ec;lia).
 split;[exact FK3|]. split;[exact O3|]. split;[exact (St4 a)|exact Rd3].
Qed.
End Rho.
Section Ten.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation irrBornK := (lin3i33_ten.irrBornK n d2 dsc).
Local Notation irrArmed := (lin3i33_ten.irrArmed n d2 dsc).
Local Notation irrOverWord := (lin3i33_ten.irrOverWord n d2 dsc).
Local Notation towerTen := (lin3i33_ten.towerTen n d2 dsc).
Local Notation kind_three := (lin3i33_ten.kind_three dsc).
Local Notation armed_facts := (lin3i33_ten.armed_facts n d2 dsc).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Theorem irr_born FbN m kd e1 (mid:Q*tape) :
 lin3i27_life.lineOK n d2 W U K (8*4^m-3) (4*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m ->
 rowP C (S (S m))+6<=e1 ->
 irrFailed n d2 dsc FbN m kd e1 mid ->
 exists dst, mid -[tm]->* dst /\ irrBornK FbN (S m) kd e1 dst.
Proof.
 intros L T He (sk & pk & tt & a & z & y1 & w & FK & KC & A2 & Bt & O & St & E & Rd).
 destruct (lin3ex6u_c_i27_grow.tower_start n d2 dsc m T) as (RA & Pay0 & LA & IB).
 destruct T as (EP & Lk & Bot & Clk & _). cbn [lowD lowR] in Clk.
 pose proof L as (K7 & Room & Lim & EP2 & R & HU & HK).
 set (dn:=dsc m) in *. set (rn:=bT m) in *. set (P:=dP dn) in *.
 assert (EC1:Pnx P=rowP C (S (S m))) by (rewrite EP;reflexivity).
 assert (Tt:rowP C (S (S m))+4<=tt).
 { destruct KC as [(_ & _ & H1 & H2)|[(_ & _ & H1 & H2)|(_ & _ & H1 & H2)]];lia. }
 rewrite <-EC1 in Tt.
 assert (HG:(tollL (Pnx P)+4100+9*p4 (S (Pnx P))<=Z.of_N (a-2))%Z).
 { pose proof (lin3e299_loose.toll_room (Pnx P) (proj2 (proj2 RA))) as TR.
   pose proof (lin3h12_route.four_le (S (Pnx P)+3) tt ltac:(lia)) as F4.
   rewrite p4plus in F4. change (p4 3) with 64%Z in F4. pose proof (four_pos (S (Pnx P))). lia. }
 destruct (long_gate dn rn (a-2) RA Pay0 HG) as (G0 & Toll & Band).
 destruct (birth_longD dn rn (a-2) w true 0 0 RA G0 Toll E) as (z' & Act & E9).
 assert (O9:overRow dn rn 0 z' (singleton (Pnx P) (sentAt dn rn 5 (a-2)))).
 { unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv dn rn 0 Pay0))). exact E9. }
 fold dn rn P in Lk,Bot,Clk.
 set (l0:=rU 0 m) in *.
 assert (Cn:forall q, cnt l0 q=4^m*q) by (intro q;unfold l0;apply rows_cnt).
 remember (4^m) as q4 eqn:Eq4.
 assert (Lk4:linked (moved l0 5) P (rowIn dn rn) 5 4).
 { apply (linked_moved l0 P (rowIn dn rn) 0 5 4). exact (linked_less _ _ _ _ 10 9 ltac:(lia) Lk). }
 assert (Bot4:botP (moved l0 5) P=Pnx (dP d2)) by (rewrite botP_moved;exact Bot).
 pose proof (botU_moved l0 0 5) as BU. change (0+5) with 5 in BU.
 assert (Ein:forall i, i<cnt (moved l0 5) 4 ->
   botF (moved l0 5) (rowIn dn rn) (botU (moved l0 5) 5+i)=childClock d2 (amK ka) (8*q4-3+i)).
 { intros i Hi. rewrite cnt_moved,Cn in Hi. rewrite botF_moved,BU,Cn.
   replace (botU l0 0+q4*5+i) with (botU l0 0+(q4*5+i)) by lia. rewrite Clk. f_equal. lia. }
 assert (L4:lin3i27_life.lineOK n d2 W U K (8*q4-3) (cnt (moved l0 5) 4)).
 { rewrite cnt_moved,Cn. replace (q4*4) with (4*q4) by lia. exact L. }
 destruct (lin3i32_kind.irr_stackK n d2 W U K FbN sk pk (moved l0 5) P (rowIn dn rn) 5 (8*q4-3) 4 z y1 w z' true 0 0 mid
   L4 Rd O St Lk4 Bot4 Ein Act FK) as (w2 & y2 & dst & Run & FK2 & O2 & St2 & Rd2).
 rewrite cnt_moved,Cn in FK2,O2,Rd2. rewrite moved_moved in St2. change (5+4) with 9 in St2.
 pose proof (stack_snoc _ _ _ _ _ _ _ St2 O9) as St3.
 pose proof (rows_moved n d2 dsc m 0) as RM. change (0+m) with m in RM. fold l0 dn rn in RM. rewrite RM in St3.
 assert (Eh:8*q4-3+q4*4=3*4^S m-3) by (rewrite (Nat.pow_succ_r' 4 m),<-Eq4;lia).
 assert (ED:2*S (thirdDate (8*q4-3))+2+8*(q4*4)=2*S (thirdDate (3*4^S m-3))+2)
   by (rewrite <-Eh;unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in FK2,Rd2. subst P. cbv zeta in Band. rewrite EC1 in St3,Band.
 exists dst. split;[exact Run|].
 exists sk,pk,tt,a,w2,y2. exists (sentAt dn rn 5 (a-2)).
 split;[exact FK2|]. split;[exact KC|]. split;[exact A2|]. split;[lia|].
 split;[rewrite <-EP;exact Band|]. split;[exact O2|]. split;[exact St3|exact Rd2].
Qed.
Theorem irr_armed FbN m kd e1 (mid:Q*tape) :
 lin3i27_life.lineOK n d2 W U K (3*4^m-3) (2*4^m) -> towerTen m ->
 2*rowP C (S m)+9<=e1 -> e1+5<=rowP C (S (S m)) ->
 irrBornK FbN m kd e1 mid ->
 exists dst, mid -[tm]->* dst /\ irrArmed FbN m kd e1 dst.
Proof.
 intros L T He1 He2 (sk & pk & tt & a & z & y0 & u & FK & KC & A2 & Bt & Bu & O & St & Rd).
 pose proof T as [(Top & Lk & Bot & Clk & Wf & Uf & Kf & Rf & HUf & HKf) _].
 cbn [lowD lowR] in Clk.
 pose proof L as (K7 & Room & Lim & EP2 & R & HU & HK).
 set (f:=dsc m) in *. set (g:=rowIn f (bT m)).
 assert (EC1:dP f=rowP C (S m)) by exact Top.
 pose proof Rf as (_ & HR & _).
 destruct (kind_three _ _ _ _ _ KC) as (_ & Ht & Hp & _).
 assert (Lo:(p4 tt<=3*(u-tollL (dP f)) /\ u-tollL (dP f)<=96*p4 tt)%Z).
 { rewrite EC1. change (rowP C (S m)) with (Pnx (rowP C m)) in *.
   set (Pm:=rowP C m) in *.
   assert (RS:RegSz (Pnx Pm)) by (rewrite <-EC1;exact (proj1 HR)).
   pose proof (lin3e299_loose.toll_room (Pnx Pm) RS) as TR.
   pose proof (proj2 (costs_positive (Pnx Pm) RS)) as TP.
   pose proof (lin3h12_route.four_le (S (Pnx Pm)+3) tt ltac:(lia)) as F4.
   rewrite p4plus in F4. change (p4 3) with 64%Z in F4.
   pose proof (lin3h12_route.four_le Pm (S (Pnx Pm)) ltac:(unfold Pnx;lia)) as F5.
   pose proof (four_pos Pm). lia. }
 destruct (armed_facts m u kd sk pk tt e1 T He1 He2 KC Lo)
   as (_ & _ & _ & _ & Sd & LA & B1 & _).
 fold f g in Sd,LA,B1.
 assert (Ri1:Rise (dP f) (g 0) (singleton (dP f) u) (merged (dP f) (g 0) u)).
 { destruct Sd as [_ Sd]. exact (lin3h28_place.loose_merge f (g 0) u LA ltac:(lia) ltac:(lia)). }
 assert (Act:routeActionsD (dP f) g 0 2 true 0 0 (singleton (dP f) u) true 0 0 (readyPair (dP f) (g 0) (g 1) u)).
 { exists true,0,0,(merged (dP f) (g 0) u).
   split;[exact (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri1))|].
   exists true,0,0,(readyPair (dP f) (g 0) (g 1) u).
   split;[exact (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _
     (proj1 (lin3e619_place.arm_pair f (g 0) (g 1) u Sd LA B1))))|]. repeat split;reflexivity. }
 fold f g in Lk,Bot,Clk.
 set (l:=rU 0 m) in *.
 assert (Cn:forall q, cnt l q=4^m*q) by (intro q;unfold l;apply rows_cnt).
 remember (4^m) as Q4 eqn:Eq4.
 rewrite <-EC1 in St.
 destruct (lin3i32_kind.irr_stackK n d2 W U K FbN sk pk l (dP f) g 0 (3*Q4-3) 2 z y0 _ _ true 0 0 mid
   ltac:(rewrite Cn;replace (Q4*2) with (2*Q4) by (clear;lia);exact L) Rd O St (linked_less _ _ _ _ 10 2 ltac:(clear;lia) Lk) Bot
   (fun i _=>Clk i) Act FK) as (w2 & y2 & dst & Run & FK2 & O2 & St2 & Rd2).
 rewrite Cn in FK2,O2,Rd2.
 assert (Eh:3*Q4-3+Q4*2=5*Q4-3) by lia.
 assert (ED:2*S (thirdDate (3*Q4-3))+2+8*(Q4*2)=2*S (thirdDate (5*Q4-3))+2) by (unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in FK2,Rd2.
 exists dst. split;[exact Run|].
 exists sk,pk,tt,w2,y2. exists u. cbv zeta. rewrite <-Eq4. fold f g. rewrite <-EC1.
 split;[exact FK2|]. split;[exact KC|]. split;[exact Lo|]. split;[exact O2|]. split;[exact St2|exact Rd2].
Qed.
Theorem irr_over FbN m kd e1 (mid:Q*tape) :
 lin3i27_life.lineOK n d2 W U K (5*4^m-3) (4^m) -> towerTen m ->
 2*rowP C (S m)+9<=e1 -> e1+5<=rowP C (S (S m)) ->
 irrArmed FbN m kd e1 mid ->
 exists dst, mid -[tm]->+ dst /\ irrOverWord FbN m kd e1 dst.
Proof.
 intros L T He1 He2 (sk & pk & tt & z & y0 & u & FK & KC & Lo & O & St & Rd).
 pose proof T as [(Top & Lk & Bot & Clk & Wf & Uf & Kf & Rf & HUf & HKf) _].
 cbn [lowD lowR] in Clk.
 pose proof L as (K7 & Room & Lim & EP2 & R & HU & HK).
 destruct (armed_facts m u kd sk pk tt e1 T He1 He2 KC ltac:(rewrite Top;exact Lo))
   as (HR & EC1 & E22 & E5 & Sd & LA & B1 & Pr & S0 & XT).
 set (f:=dsc m) in *. set (g:=rowIn f (bT m)) in *.
 destruct (kind_three _ _ _ _ _ KC) as (K3 & Ht & Hp & Hq).
 assert (DG:directGuard sk pk (S (Pnx (dP f)))).
 { apply (lin3h61_kind.guard_three sk pk (S (Pnx (dP f))) e1 E22 ltac:(lia)
     ltac:(rewrite EC1;change (rowP C (S m)) with (Pnx (rowP C m)) in *;unfold Pnx in *;lia) K3). }
 fold f g in Lk,Bot,Clk.
 set (l:=rU 0 m) in *.
 assert (Cn:forall q, cnt l q=4^m*q) by (intro q;unfold l;apply rows_cnt).
 pose proof (pow4_pos m) as Pq. remember (4^m) as Q4 eqn:Eq4.
 pose proof (botU_moved l 0 2) as BU. change (0+2) with 2 in BU.
 rewrite <-EC1 in St.
 destruct (exit_rho n d2 W U K FbN sk pk (moved l 2) (dP f) g 2 (5*Q4-3) z y0 _ _ (dP f) mid
   ltac:(rewrite cnt_moved,Cn;replace (Q4*1) with Q4 by (clear;lia);exact L) Rd O St
   (linked_moved l (dP f) g 0 2 1 (linked_less _ _ _ _ 10 3 ltac:(clear;lia) Lk))
   ltac:(rewrite botP_moved;exact Bot)
   ltac:(intros i Hi;rewrite cnt_moved,Cn in Hi;rewrite botF_moved,BU,Cn;
         replace (botU l 0+Q4*2+i) with (botU l 0+(Q4*2+i)) by (clear - l;lia);rewrite Clk;f_equal;(clear - Eq4 Pq;lia))
   XT HR DG FK) as (rho & a & w2 & y2 & dst & Hr & A2 & PB & Run & FK2 & O2 & St2 & Rd2).
 rewrite cnt_moved,Cn in FK2,O2,Rd2. rewrite moved_moved in St2. change (2+1) with 3 in St2.
 assert (Eh:5*Q4-3+Q4*1=6*Q4-3) by lia.
 assert (ED:2*S (thirdDate (5*Q4-3))+2+8*(Q4*1)=2*S (thirdDate (6*Q4-3))+2) by (unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in FK2,Rd2.
 pose proof (lin3i33_row.merged_paid f Wf (childClock (lowD d2 dsc m) (lowR n d2 dsc m)) Uf Kf Rf HUf HKf u pk a) as Paid.
 rewrite <- (baseT_low n d2 dsc m) in Paid. specialize (Paid Pr S0 PB).
 exists dst. split;[exact Run|].
 exists sk,pk,tt,rho. exists (N.to_nat (a-2)). exists w2,y2. eexists. cbv zeta. rewrite <-Eq4.
 change (rowP C (S (S m))) with (Pnx (rowP C (S m))). rewrite <-EC1.
 split;[exact KC|]. split;[exact Hr|]. split;[exact PB|]. split;[exact FK2|]. split;[exact O2|].
 split;[exact St2|]. split;[exact Paid|exact Rd2].
Qed.
End Ten.
End lin3i33_ten.

Module lin3i41_tenf.
Import Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3h12_route lin3e41_tow lin3e536_flow lin3e306_gap lin3e20_zone lin3e223_place lin3h17_e512_turn
 lin3e525_tick lin3h22_values lin3e42_fast lin3e570_row lin3e570_slots lin3e570_lift lin3e570_chain lin3e565_seed lin3h50_lift lin3h53_stack lin3i25_sizes.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Import lin3i27_grow lin3e570_quiet lin3i33_ten.
Local Notation farK := lin3h61_kind.farK.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Notation atTen := lin3e640_stop.atTen.
Section TenF.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation rU := (rowsUp n d2 dsc).
Definition irrTenF (FbN:N) (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (c:Q*tape) : Prop :=
 let h:=13*4^m-3 in let D:=2*S (thirdDate h)+2 in let C2:=rowP C (S (S m)) in
 exists sk pk tt rho z y0 w,
  kindCase kd sk pk tt e1 /\
  farK n FbN (nextKind sk rho) (nextSize sk pk (S C2) rho) (2*D+3) (rowK ka D z) c /\
  overRow d2 (amK ka) h z y0 /\ stackOver (moved (rU 0 m) 10) y0 w /\
  lin3i13_top.holdAt (dP (dsc m)) w /\ readyK ka D.
End TenF.
Import lin3e532_budget lin3h12_route lin3e226_space lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation emptySlots := lin3e570_lift.emptySlots.
Section MergedF.
Variables (f:ldat) (W:Z) (x:nat->Z) (U K:nat).
Hypothesis R : lin3x17_row.rowRect f W x U K.
Hypothesis HU : 9<=U.
Hypothesis HK : 4<=K.
(* The last seven visits pay for the contact. Keep the resulting
   contact itself so neither caller needs to recover the price data. *)
Local Notation P := (dP f).
Local Notation r := (x 0).
Local Notation g := (rowIn f r).
Theorem ten_blockF (v pk:nat) z (a:bool) (p y:nat) :
 (forall y:Z,((dlam f*y+dkap f) mod 4=3)%Z) -> P mod 4=0 ->
 RegA (Pnx P) -> 20<=pk -> pk+6<=S (Pnx P) -> payBand pk (S (Pnx P)) v ->
 emptySlots f r 3 (N.of_nat v) z [] ->
 exists w, routeActionsD P g 3 7 a p y z a p y w /\ lin3i13_top.holdAt P w.
Proof.
 intros Res Mod RC L20 L6 Pay E.
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 assert (Fu:forall i, i<=9 -> rowFund f r i).
 { intros i Hi. apply (lin3ex6u_c_h50_bridge.rect_fund f W x U K R i ltac:(lia)).
   pose proof (Nat.Div0.div_le_mono i 9 2 Hi) as Hd. change (9/2) with 4 in Hd. lia. }
 pose proof (lin3ex6u_c_h50_bridge.rect_hit f W x U K R 1 ltac:(lia) ltac:(lia)) as Hh. cbv zeta in Hh.
 change (2*1+1+3) with 6 in Hh. change (2*1+1) with 3 in Hh.
 assert (FF:lin3e630_seed.fourFund f r 3).
 { split;[intros i Hi;apply Fu;lia|exact (proj1 Hh)]. }
 destruct (lin3e630_seed.payment_gate f r 3 v pk HR L20 L6 Pay FF) as [G N1].
 set (u:=sentAt f r 3 (N.of_nat v)) in *.
 destruct (action_still _ _ _ _ _ _ _ _ (lin3e572_nine.new_single P p u HR N1) eq_refl) as (Ri & _).
 destruct (route_fourD f r 3 _ z a p y [] a p y _ HR eq_refl G E
   (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri))) as (w1 & A1 & (P7 & V7 & T7)).
 destruct (row_three f r 7 _ w1 a p (fun i Hi=>Fu i ltac:(lia)) P7 V7) as (w & A2 & P10 & T10 & V10).
 rewrite (lin3e570_slots.odd_slots f r 7 _ eq_refl) in V10.
 exists w. split.
 { exact (lin3h12_route.actions_joinD _ _ 4 3 3 _ _ _ _ _ _ _ _ _ _ _ _ A1 (proj2 (rows_still _ _ _ _ _ _ _ _ _ y A2))). }
 eexists. refine (lin3i13_top.contact_prices f r pk v w HR
   (conj (lin3i37_row.rect_viable _ _ _ _ _ R) (conj Mod Res))
   (lin3e288_class.max_width _ HD) L20 Pay _ _ _).
 - unfold atTen. cbv zeta. fold u.
   split;[exact P10|]. split;[rewrite V10;reflexivity|]. split;[rewrite T10;exact T7|].
   split;[exact N1|]. split.
   + unfold lin3e306_gap.short_gap,narrowSeed in *. lia.
   + intros x0 t0. exact (lin3e536_block.no_upper_merge (Pnx P) u x0 t0 RC N1).
 - unfold lin3e738_exact.exactTen. change (6-3) with 3.
   rewrite (lin3e737_slots.odd_quiet f r 3 eq_refl). exact V10.
 - split;[split;[|exact (proj1 Hh)]|];intros;apply Fu;lia.
Qed.
End MergedF.
Import lin3r_rules lin3e35_kap lin3f07_parent lin3h12_route lin3e20_zone lin3e570_ready lin3i25_band lin3i32_tok lin3i32_exit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation scales5 := lin3e249_guard.scales5.
Section TenF.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation irrTenF := (lin3i41_tenf.irrTenF n d2 dsc).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Local Notation bT := (baseT n d2 dsc).
Local Notation rU := (rowsUp n d2 dsc).
Theorem irr_tenF FbN m kd e1 (mid:Q*tape) :
 lin3i27_life.lineRoom 0 n d2 W U K (6*4^m-3) (7*4^m) -> lin3i33_ten.towerTen n d2 dsc m ->
 RegA (rowP C (S (S m))) -> 22<=e1 -> e1+5<=rowP C (S (S m)) ->
 irrOverWord n d2 dsc FbN m kd e1 mid ->
 exists dst, mid -[tm]->* dst /\ irrTenF FbN m kd e1 dst.
Proof.
 intros L T RC E22 He2 (sk & pk & tt & rho & v & z & y0 & w & KC & Hr & PB & FK & O & St & E3 & Rd).
 pose proof T as [(Top & Lk & Bot & Clk & Wf & Uf & Kf & Rf & HUf & HKf) Res].
 cbn [lowD lowR] in Clk.
 pose proof L as (K7 & Room & Lim & EP2 & R & HU & HK).
 set (f:=dsc m) in *. set (g:=rowIn f (bT m)).
 assert (EC1:dP f=rowP C (S m)) by exact Top.
 change (rowP C (S (S m))) with (Pnx (rowP C (S m))) in *. rewrite <-EC1 in *.
 destruct (lin3i33_ten.kind_three dsc _ _ _ _ _ KC) as (K3 & Ht & Hp & Hq).
 assert (Mod:dP f mod 4=0).
 { rewrite EC1. change (Pnx (rowP C m) mod 4=0). generalize (rowP C m). intro P.
   unfold Pnx. replace (4*P+8) with ((P+2)*4) by lia. apply Nat.Div0.mod_mul. }
 pose proof (lin3i41_tenf.ten_blockF f Wf (childClock (lowD d2 dsc m) (lowR n d2 dsc m)) Uf Kf Rf HUf HKf v pk w true 0 0 Res Mod RC ltac:(lia) ltac:(lia) PB) as Block.
 rewrite <- (baseT_low n d2 dsc m) in Block. destruct (Block E3) as (w' & Act & Hold).
 fold f g in Lk,Bot,Clk.
 set (l:=rU 0 m) in *.
 assert (Cn:forall q, cnt l q=4^m*q) by (intro q;unfold l;apply rows_cnt).
 pose proof (pow4_pos m) as Pq. remember (4^m) as Q4 eqn:Eq4.
 pose proof (botU_moved l 0 3) as BU. change (0+3) with 3 in BU.
 destruct (lin3i32_kind.irr_stackK n d2 W U K FbN _ _ (moved l 3) (dP f) g 3 (6*Q4-3) 7 z y0 _ _ true 0 0 mid
   ltac:(rewrite cnt_moved,Cn;replace (Q4*7) with (7*Q4) by (clear;lia);exact L) Rd O St
   (linked_moved l (dP f) g 0 3 7 Lk)
   ltac:(rewrite botP_moved;exact Bot)
   ltac:(intros i Hi;rewrite cnt_moved,Cn in Hi;rewrite botF_moved,BU,Cn;
         replace (botU l 0+Q4*3+i) with (botU l 0+(Q4*3+i)) by (clear - l;lia);rewrite Clk;f_equal;(clear - Eq4 Pq;lia))
   Act FK) as (w2 & y2 & dst & Run & FK2 & O2 & St2 & Rd2).
 rewrite cnt_moved,Cn in FK2,O2,Rd2. rewrite moved_moved in St2. change (3+7) with 10 in St2.
 assert (Eh:6*Q4-3+Q4*7=13*Q4-3) by lia.
 assert (ED:2*S (thirdDate (6*Q4-3))+2+8*(Q4*7)=2*S (thirdDate (13*Q4-3))+2) by (unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in FK2,Rd2.
 exists dst. split;[exact Run|].
 exists sk,pk,tt,rho. exists w2. exists y2. exists w'. cbv zeta. rewrite <-Eq4.
 change (rowP C (S (S m))) with (Pnx (rowP C (S m))). rewrite <-EC1.
 split;[exact KC|]. split;[exact FK2|]. split;[exact O2|].
 split;[exact St2|]. exact (conj Hold Rd2).
Qed.
(* Once the last row is born the same ten visits finish a line of
   any height. At height zero no other row lies above it. *)
Theorem born_ten FbN m kd e1 (mid:Q*tape) :
 lin3i27_life.lineRoom 0 n d2 W U K (3*4^m-3) (10*4^m) ->
 lin3i33_ten.towerTen n d2 dsc m ->
 RegA (rowP C (S (S m))) ->
 2*rowP C (S m)+9<=e1 -> e1+5<=rowP C (S (S m)) ->
 lin3i33_ten.irrBornK n d2 dsc FbN m kd e1 mid ->
 exists dst, mid -[tm]->+ dst /\ irrTenF FbN m kd e1 dst.
Proof.
 intros L TT RC He1 He2 F1.
 pose proof (pow4_pos m) as P.
 assert (E8:8<=rowP C (S m)) by (change (rowP C (S m)) with (Pnx (rowP C m));unfold Pnx;lia).
 pose proof (fun t=>lin3i33_ten.line_less n d2 W U K 0 t (3*4^m-3) (10*4^m)) as Cut.
 destruct (lin3i33_ten.irr_armed n d2 W U K dsc FbN m kd e1 mid
   (Cut 2 (3*4^m-3) (2*4^m) ltac:(lia) ltac:(lia) L) TT He1 He2 F1) as (c2 & Run2 & F2).
 destruct (lin3i33_ten.irr_over n d2 W U K dsc FbN m kd e1 c2
   (Cut 2 (5*4^m-3) (4^m) ltac:(lia) ltac:(lia) L) TT He1 He2 F2) as (c3 & Run3 & F3).
 destruct (irr_tenF FbN m kd e1 c3
   (Cut 0 (6*4^m-3) (7*4^m) ltac:(lia) ltac:(lia) L) TT RC ltac:(lia) He2 F3) as (c4 & Run4 & F4).
 exists c4. split;[|exact F4].
 exact (evstep_progress_trans _ _ _ _ Run2 (progress_evstep_trans _ _ _ _ Run3 Run4)).
Qed.
Theorem irr_fail_tenF FbN m kd e1 (mid:Q*tape) :
 lin3i27_life.lineOK n d2 W U K (8*4^m-3) (44*4^m) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc m -> lin3i33_ten.towerTen n d2 dsc (S m) ->
 RegA (rowP C (S (S (S m)))) ->
 2*rowP C (S (S m))+9<=e1 -> e1+5<=rowP C (S (S (S m))) ->
 irrFailed n d2 dsc FbN m kd e1 mid ->
 exists dst, mid -[tm]->+ dst /\ irrTenF FbN (S m) kd e1 dst.
Proof.
 intros L T TT RC He1 He2 F.
 pose proof (Nat.pow_succ_r' 4 m) as E4.
 assert (E8:8<=rowP C (S (S m))) by (change (rowP C (S (S m))) with (Pnx (rowP C (S m)));unfold Pnx;lia).
 destruct (lin3i33_ten.irr_born n d2 W U K dsc FbN m kd e1 mid (lin3i33_ten.line_less n d2 W U K 2 2 (8*4^m-3) (44*4^m) (8*4^m-3) (4*4^m) ltac:(lia) ltac:(lia) L) T ltac:(lia) F)
   as (c1 & Run1 & F1).
 destruct (born_ten FbN (S m) kd e1 c1
   (lin3i33_ten.line_less n d2 W U K 2 0 (8*4^m-3) (44*4^m) (3*4^(S m)-3) (10*4^(S m)) ltac:(lia) ltac:(lia) L)
   TT RC He1 He2 F1) as (c2 & Run2 & F2).
 exists c2. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|exact F2].
Qed.
Theorem irr_grown_tenF FbN res fc m0 y (mid:Q*tape) v r0 X kd hd bb st :
 let M:=ka-6 in let f:=farX e C (ka-4) in let e1:=2+v+f in
 7<=ka -> m0<=M ->
 (forall j, m0<=j<M -> lin3i27_life.lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ lin3ex6u_c_i27_grow.towerOK n d2 dsc j) ->
 lin3i27_life.lineOK n d2 W U K (3*4^M-3) (49*4^M) -> lin3ex6u_c_i27_grow.towerOK n d2 dsc M -> lin3i33_ten.towerTen n d2 dsc (S M) ->
 ka<=5*P0K ka ->
 creditAt res e fc -> irrBand n res -> (Z.of_nat fc<p4 (f-3))%Z -> scales5 f v ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 gapOK n fc m0 y ->
 RegA (rowP C (S (S (S M)))) -> 2*rowP C (S (S M))+9<=e1 -> e1+5<=rowP C (S (S (S M))) ->
 irrGrown n d2 dsc FbN (lin3f07_parent.endTail st) m0 y mid ->
 exists dst, mid -[tm]->+ dst /\ irrTenF FbN (S M) kd e1 dst.
Proof.
 intros M f e1 K9 HM H L TM TT HP Cr Band Top K5 Mg Kn GO RC He1 He2 G.
 pose proof (pow4_pos M) as Pm.
 destruct (lin3i32_exit.irr_to_fail n d2 W U K dsc FbN res fc m0 y mid v r0 X kd hd bb st K9 HM H
   (lin3i33_ten.line_less n d2 W U K 2 2 (3*4^M-3) (49*4^M) (3*4^M-3) (5*4^M) ltac:(lia) ltac:(lia) L) TM HP Cr Band Top K5 Mg Kn GO G)
   as (c1 & Run1 & F1).
 destruct (irr_fail_tenF FbN M kd e1 c1
   (lin3i33_ten.line_less n d2 W U K 2 2 (3*4^M-3) (49*4^M) (8*4^M-3) (44*4^M) ltac:(clear - M;lia) ltac:(clear - M Pm;lia) L) TM TT RC He1 He2 F1)
   as (c2 & Run2 & F2).
 exists c2. split;[|exact F2]. exact (progress_trans _ _ _ _ Run1 Run2).
Qed.
End TenF.
End lin3i41_tenf.

Module lin3f78_len.
Import lin3r_round lin3k_phi lin3e17_val lin3e98_frz0 lin3s3_vdesc lin3e133_vlife lin3e106_cons lin3b1_jump lin3e0_fastphi lin3e105_skel lin3e136_foldv
 lin3e131_foldw lin3e126_foldz lin3e107_cfold lin3e133_foldv lin3e740_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma train_cells n : tlenN (dtsN n)+4<=3*Lp n+1.
Proof.
 induction n as [|n IH];[cbn;lia|].
 cbn [dtsN tlenN Lp]. rewrite N2Nat.inj_mul,LpF_eq,LpN_eq,Nat2N.id.
 change (N.to_nat 6) with 6. lia.
Qed.
Lemma Lp_p4 n : (3*Z.of_nat (Lp n)+1=p4 (S n))%Z.
Proof.
 induction n as [|n IH].
 - rewrite p4S',p4_eq. cbn. lia.
 - cbn [Lp]. rewrite (p4S' (S n)). lia.
Qed.
Lemma p4_up a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma p4_lin n : (4*Z.of_nat n+40<=p4 (n+3))%Z.
Proof.
 induction n as [|n IH].
 - rewrite p4_eq. cbn. lia.
 - change (S n+3) with (S (n+3)). rewrite p4S'. lia.
Qed.
Lemma p4_lin' P : 3<=P -> (4*Z.of_nat P+28<=p4 P)%Z.
Proof. intro H. pose proof (p4_lin (P-3)) as E. replace (P-3+3) with P in E by lia. lia. Qed.
Lemma pay_Z P : Z.of_nat (finishPay P)=p4 P.
Proof. unfold finishPay. pose proof (p4_up 0 P ltac:(lia)) as E. rewrite (p4_eq 0) in E. cbn in E. lia. Qed.
Lemma train_len P p : p+2<=P -> 3<=P -> (Z.of_nat (ilenV (finalItems P p))<=6*p4 P)%Z.
Proof.
 intros H H3. cbn [finalItems ilenV ilenV1 ilenW1 olenZ1 olen1 lin3e233_pass.lastObj]. rewrite Nat2N.id.
 pose proof (train_cells (S (S p))) as T. pose proof (Lp_p4 (S (S p))) as E.
 pose proof (p4_up (S (S (S p))) (S P) ltac:(lia)) as M. rewrite (p4S' P) in M.
 pose proof (pay_Z P) as Y. pose proof (p4_lin' P H3) as Lin. lia.
Qed.
Lemma plain_len P p : p+2<=P -> 3<=P ->
 (Z.of_nat (length (fzBL (S p) (Nfz (S p)+finishPay P)))<=6*p4 P)%Z.
Proof.
 intros H H3. unfold fzBL. rewrite !length_app,!lin3e107_cons.len_p1,flat_len.
 pose proof (rl_fz (S p)) as R. pose proof (Lp_p4 (S p)) as E.
 pose proof (p4_up (S (S p)) P ltac:(lia)) as M.
 pose proof (pay_Z P) as Y. pose proof (p4_lin' P H3) as Lin. lia.
Qed.
Lemma frozen_len P p Y : Tp :: T1 :: Y=XV (S p) (2*Lp (S p)-1) -> p+2<=P -> 3<=P ->
 (Z.of_nat (length (fzWL (S p) Y (NV (S p)+finishPay P)))<=6*p4 P)%Z.
Proof.
 intros EY H H3. rewrite (fzWL_len (S p) Y ltac:(lia) EY).
 pose proof (Lp_p4 (S p)) as E. pose proof (p4_up (S (S p)) P ltac:(lia)) as M.
 pose proof (pay_Z P) as Z. pose proof (p4_lin' P H3) as Lin. lia.
Qed.
End lin3f78_len.

Module lin3f84_kind.
Import lin3b2_rle lin3e107_cfold lin3e714_reserve lin3e51_wakef lin3e98_frz0 lin3e740_train lin3e740_end lin3e714_train lin3f10_guard lin3e626_kind
 lin3e133_vlife lin3e133_foldv lin3e93_sweep lin3f39_wake lin3f44_endv lin3f83_kind.
Local Open Scope nat_scope.
Local Opaque p4.
Theorem far_end_train4 r P hh q p b s R :
 rOK r -> trainRoom P q p -> suffix DeathTrain p=den R 0inf ->
 margin r (p4 P) KE hh q b s ->
 exists obj len st q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  (0<=p4 P)%Z /\ margin r (p4 P) KV hh q' b' st /\ q'=q+p+5 /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 Room Tail H.
 destruct (far_train3 r P hh q p b s ltac:(unfold rOK in R0;lia) Room H) as (a & V & M).
 do 2 eexists. exists a,(q+p+5). eexists.
 split;[exact (lin3f79_base.sweep_lawCV _ _ _ V)|]. split.
 - rewrite <-Tail,(lin3e740_finish.tail_items p P). reflexivity.
 - split;[rewrite p4_eq;apply Z.pow_nonneg;lia|split;[exact M|split;[reflexivity|apply lin3f78_len.train_len;unfold trainRoom in Room;lia]]].
Qed.
Theorem wake_end4 r P hh y b p s R :
 rOK r -> 128<=p -> p+2<=P -> 66<=y -> y+p+5<=limit p -> hh<=1 ->
 suffix PlainB p=den R 0inf -> margin r (p4 P) KE hh y b s ->
 exists obj len st h' q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  margin r (p4 P) K1 h' q' b' st /\ y+p+3<=q'<=y+p+4 /\ h'+hh=1 /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 L LP Q U Hh Tail H. assert (Room:trainRoom P y p) by (unfold trainRoom;lia). pose proof (room_up _ _ _ Room) as Y.
 destruct (woken r P hh y b p s (proj1 R0) Room Hh H) as (a & F & Wk & _).
 destruct (lin3e741_train.train_after r P (1-hh) (y+hh) p a (proj1 R0) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as (d & E & Good).
 exists (fun rr => fzB (S p) ([S0]^^(Nfz (S p)+finishPay P) *> rr)),(length (fzBL (S p) (Nfz (S p)+finishPay P))),d,(1-hh),(y+hh+p+3). eexists.
 split;[exact (wake_join _ _ _ _ _ (Wk _) E)|]. split;[rewrite lin3e44_reach.zeros_blank,<-Tail;reflexivity|]. split;[exact Good|]. split;[lia|]. split;[lia|apply lin3f78_len.plain_len;lia].
Qed.
Theorem end_v4 r P hh y b p s R :
 rOK r -> 128<=p -> p+2<=P -> 66<=y -> y+p+5<=limit p -> hh<=1 ->
 suffix FrozenV p=den R 0inf -> margin r (p4 P) KE hh y b s ->
 exists obj len st h' q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  margin r (p4 P) KE h' q' b' st /\ y+p+2+hh<=q'<=y+p+5 /\ h'=hh /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 L LP Q U Hh Tail H. assert (Room:trainRoom P y p) by (unfold trainRoom;lia). pose proof (room_up _ _ _ Room) as Y.
 destruct (fzV_fzW (S p) ltac:(lia)) as (YY & EY & FW).
 destruct (woken r P hh y b p s (proj1 R0) Room Hh H) as (a & F & _ & Wk).
 destruct (vtrain_after3 r P (1-hh) (y+hh) p a R0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as (d & h' & q' & E & Good & Sz & HA & HB).
 exists (fun rr => fzW (S p) YY ([S0]^^(NV (S p)+finishPay P) *> rr)),(length (fzWL (S p) YY (NV (S p)+finishPay P))),d,h',q'. eexists.
 split;[exact (wakeV_join _ _ _ _ _ _ (Wk YY _ EY) E)|]. split;[rewrite lin3e44_reach.zeros_blank,<-FW,<-Tail;reflexivity|]. split;[exact Good|].
 split;[lia|]. split;[|apply (lin3f78_len.frozen_len P p YY EY);lia]. destruct hh as [|[|hh]];[exact (HA eq_refl)|exact (HB eq_refl)|lia].
Qed.
Theorem far_end_d4 r P kind hh y b N s R :
 rOK r -> 128<=N -> N+2<=P -> 66<=y -> y+N+5<=limit N -> hh<=1 -> farOKd kind KE ->
 suffix kind N=den R 0inf -> margin r (p4 P) KE hh y b s ->
 exists obj len st r' X' k' h' q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  rOK r' /\ (0<=X')%Z /\ margin r' X' k' h' q' b' st /\ y+N+2+hh<=q'<=y+N+5 /\ endKind kind hh k' h' /\ (kind=DeathTrain -> q'=y+N+5) /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 L LP Q U Hh OK Tail H.
 assert (X0:(0<=p4 P)%Z) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 destruct kind;cbn [farOKd] in OK;try contradiction.
 - destruct (far_end_train4 r P hh y N b s R R0 ltac:(unfold trainRoom;lia) Tail H)
     as (obj & len & st & q' & b' & Run & E & _ & M & Sz & Ln).
   exists obj,len,st,r,(p4 P). exists KV,hh,q',b'.
   split;[exact Run|]. split;[exact E|]. split;[exact R0|]. split;[exact X0|]. split;[exact M|]. split;[lia|split;[split;reflexivity|split;[intros _;exact Sz|exact Ln]]].
 - destruct (wake_end4 r P hh y b N s R R0 L LP Q U Hh Tail H)
     as (obj & len & st & h' & q' & b' & Run & E & M & Sz & HH & Ln).
   exists obj,len,st,r,(p4 P). exists K1,h',q',b'.
   split;[exact Run|]. split;[exact E|]. split;[exact R0|]. split;[exact X0|]. split;[exact M|]. split;[lia|split;[split;[reflexivity|exact HH]|split;[discriminate|exact Ln]]].
 - destruct (end_v4 r P hh y b N s R R0 L LP Q U Hh Tail H)
     as (obj & len & st & h' & q' & b' & Run & E & M & Sz & HH & Ln).
   exists obj,len,st,r,(p4 P). exists KE,h',q',b'.
   split;[exact Run|]. split;[exact E|]. split;[exact R0|]. split;[exact X0|]. split;[exact M|]. split;[lia|split;[split;[reflexivity|exact HH]|split;[discriminate|exact Ln]]].
Qed.
End lin3f84_kind.
