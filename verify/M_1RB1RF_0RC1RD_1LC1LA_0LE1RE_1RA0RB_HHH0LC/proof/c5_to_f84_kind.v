(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c6_to_z09_h2 d0_to_e18_cycle e0_to_e0_fastphi e112_to_e216_room e126_to_e133_vlife e126_to_e402_gate e131_to_f79_base
 e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e206_to_e482_bill e206_to_e618_low e210_to_e690_price e221_to_e308_gate
 e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue
 e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e39_to_e311_floor e39_to_w48_pow e407_to_e490_ten e415_to_e415_join e478_to_e478_gen e494_to_h10_route e495_to_e498_short
 e508_to_e510_size e50_to_e87_run e53_to_e231_rear e540_to_e559_prefix e556_to_i44_tape e558_to_e583_call e573_to_e601_four e595_to_e595_mass e595_to_e595_range
 e59_to_f07_parent e619_band_to_band e724_to_xv5_poly e741_to_v07_marg e84_to_e734_frozen e93_to_e191_boundary e98_frz0_to_wake e98_to_e106_ev f10_to_f10_stage h17_to_x17_mark
 r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h61_kind.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e366_train lin3e227_relay lin3e281_clear lin3e20_zone lin3e279_rows lin3b2_rle lin3h05_origin
 lin3h07_young lin3e233_train lin3h07_free lin3e233_mark lin3e93_sweep lin3e583_pass lin3e526_stop lin3e42_fast lin3e626_kind lin3e626_leaf lin3e626_direct
 lin3e292_room.
Local Open Scope nat_scope.
Local Opaque cleared zoneT roomAtO.
Definition farAs n (Side:list run->Prop) Q z c :=
 exists R, Side R /\ freeAtT n R Q z c.
Definition farK n (s:suffixKind) p := farAs n (fun R=>suffix s p=den R 0inf).
Import lin3e631_shape.
Lemma return_bounds k e :
 e<=returnHeight k e+2 /\ returnHeight k e<=e+1 /\
 e<=returnWidth k e+2 /\ returnWidth k e<=e.
Proof. destruct k;cbn [returnHeight returnWidth];lia. Qed.
Lemma guard_return k q e :
 22<=e -> e+6<=q -> q<=2*e-5 ->
 directGuard (returnKind k) (returnWidth k e) q.
Proof.
 destruct k;cbn [returnKind returnWidth directGuard];unfold separation,lin3e233_mark.scales3;lia.
Qed.
End lin3h61_kind.

Module lin3h21_fail.
Import lin3e626_leaf lin3r_rules lin3b2_rle lin3c3_marker lin3e107_cfold lin3e197_span lin3e213_train lin3e221_loop lin3e223_place lin3e227_relay
 lin3e233_pass lin3e233_mark lin3e233_train lin3e249_guard lin3e249_fall lin3e279_rows lin3e281_clear lin3e41_tow lin3e526_stop lin3e190_merge lin3e626_kind
 lin3e631_shape lin3e631_frozen lin3h05_origin lin3h07_young lin3e233_end lin3e247_paid lin3h09_side lin3h10_exit lin3h11_token lin3h12_token lin3h61_kind
 lin3e93_sweep lin3e247_value lin3e9_inv lin3r_round.
Local Open Scope nat_scope.
(* The input kind fixes both coordinates of the returning suffix.
   Read the actual gap, including any extra cell from the train. *)
Theorem fail_shortK n Q d ds row t c p b v k :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let j:=child_size (d::ds) in let f:=3+z3 j p in let e:=2+v+f in
 dP d=upperP ka -> scales3 j p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 j p))%Z -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 farAs n (farSide true (S (S p)) b (suffix (shortSuffix k) (v-1)))
    Q (zoneT (d::ds) (row::t) []) c ->
 exists a dst, (2<=a)%N /\ returnBand k e a /\ c -[tm]->+ dst /\
 farK n (returnKind k) (returnWidth k e) (S Q)
   (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr j f e E Size K Band Room H (R & Far & Free).
 set (B:=amount5 p b (leafMass (d::ds) (row::t) rr)).
 assert (Pd:paid4 p<=b) by (pose proof (paid4_eq p);lia).
 destruct (paid_stop n R Q d ds row t c p b _ E Size Pd Room H Far Free)
   as (Mid & Cap & Bs & src & (W & Z & u & Rep & Mass & ->) & Shift).
 pose proof (amount5_bound _ _ _ _ Size Cap Band) as Bound.
 change (Z.of_nat B<=p4 f)%Z in Bound. pose proof (four_pos f).
 destruct (contact5 j p _ b W Z u (ls (freeLeftT n Q) (btoks Bs)) (suffix (shortSuffix k) (v-1)) Size Mid Band Rep)
   as (Within & Ready).
 assert (Eq:full KE [] W u (N.to_nat Z+(b-paid4 p))=B).
 { unfold B,amount5,full. fold ka rr in Mass. cbn [clS after3] in Mass. rewrite <-Mass. apply Nat.add_assoc. }
 rewrite Eq in Ready.
 destruct (finish_even k f v _ B _ _ K Within ltac:(lia) Ready)
   as ((T & Tail) & a & out & Two & Paid & End & Exit).
 rewrite Tail in Exit.
 destruct (Shift T a _ Two End Exit) as (dst & Run & Next).
 exists a,dst. split;[exact Two|]. split;[exact Paid|]. split;[exact Run|].
 exists T. exact (conj Tail Next).
Qed.
End lin3h21_fail.

Module lin3i32_birth.
Import lin3e20_zone lin3e93_sweep lin3e614_save lin3e631_shape.
Local Open Scope nat_scope.
(* The original height bounds are strong enough for every suffix.
   The factor 64 costs precisely three additional powers of four. *)
Lemma large_return P kd e a :
 2*Pnx P+9<=e -> e+5<=Pnx (Pnx P) -> returnBand kd e a -> largeToken P a.
Proof.
 intros L H [Low High]. pose proof (lin3h61_kind.return_bounds kd e).
 split;[eapply Z.le_trans;[|exact Low];apply lin3e216_room.compare_p4;lia|].
 pose proof (lin3e216_room.compare_p4 (returnHeight kd e+3) (Pnx (Pnx P)) ltac:(lia)) as Top.
 rewrite lin3e214_end.p4plus in Top. change (p4 3) with 64%Z in Top. lia.
Qed.
End lin3i32_birth.

Module lin3f83_kind.
Import lin3e17_val lin3e0_fastphi lin3e714_reserve lin3e740_end lin3e707_cost lin3e714_train lin3f10_guard lin3e626_kind lin3e126_foldz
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
 exists d h' q',vtrainV a (dtsN (S p)) (N.of_nat (finishPay P))=Some d /\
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
 - unfold vtrainV. rewrite Train. exact O.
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
Import Individual62 lin3r_round lin3t_round lin3b1_jump lin3w_episodes lin3e93_sweep lin3e714_reserve lin3f07_parent lin3e197_span lin3f83_class
 lin3e626_kind lin3c3_marker.
Local Open Scope nat_scope.
Lemma dead_split w r : deadTail w r = rs [T1;T0] ([S0]^^w *> r).
Proof.
 unfold deadTail. change (T1::T0::repeat Tp w) with ([T1;T0]++repeat Tp w).
 rewrite <-lin3w_episodes.rs_rep_nil,!rs_flat. unfold flat. rewrite flat_map_app,Str_app_assoc. reflexivity.
Qed.
Import lin3e631_shape.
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
   replace (S b) with (b+1) by lia. rewrite zeros_add. reflexivity.
 - destruct Hd;[|discriminate]. cbn [shortGap shortSuffix suffix endTail].
   unfold e136_to_e608_balance.lin3e136_frz.freeze_tape. cbn [isV kT tc].
   replace (S v-1) with v by lia. replace (S (v-1)) with v by lia. reflexivity.
Qed.
End lin3h23_blank.

Module lin3i41_tenf.
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e221_loop lin3e223_place lin3e626_kind lin3e631_shape
 lin3e636_base lin3h53_stack lin3i25_sizes lin3e588_cost lin3xw3_top.
Local Open Scope nat_scope.
Definition irrTenF n m kd e1 (c:Q*tape) :=
 let C:=Pnx (upperP (level n)) in let q:=S (rowP C (S (S m))) in
 let s:=returnKind kd in let p:=returnWidth kd e1 in
 exists rho R w,
  suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
  layersAt (rD (level n)) (lineR (level n)) 0 (S m) (callState true n) R 10 w c /\
  lin3i13_top.holdAt (dP (rD (level n) (S m))) w.
End lin3i41_tenf.

Module lin3f78_len.
Import lin3r_round lin3k_phi lin3e17_val lin3e98_frz0 lin3s3_vdesc lin3e133_vlife lin3e106_cons lin3b1_jump lin3e0_fastphi lin3e105_skel
 lin3e126_foldz lin3e107_cfold lin3e133_foldv lin3e740_end lin3e93_sweep.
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
Lemma train_len P p : p+2<=P -> 3<=P -> (Z.of_nat (olen1 (finalTrain P p))<=6*p4 P)%Z.
Proof.
 intros H H3. cbn [finalTrain olen1 lin3e233_pass.lastObj]. rewrite Nat2N.id.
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
 split;[exact (lin3f79_base.vobj_ok _ _ _ V)|]. split.
 - rewrite <-Tail. symmetry. exact (lin3e426_train.tail_blank p (finishPay P)).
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
