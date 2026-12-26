(* lin3xx7_slot (stage lin3xx7): THE WORD ABOVE A CARRYING ROW TAKES THE VISIT, ANY ROW FOUR OR HIGHER, PRICE UP TO 11/2 TOPS.
   all_edge : lin3e580_sound.all_sound with 15Y+16 <= 44*4^n in place of 2Y <= 5*4^n (the four windows: lin3xx6_child.root_edge, lin3e772_chain.frozen_child_margin, lin3xx7_ad, lin3xx7_cd).
   slot_up  : lin3e581_paid.paid_hit gives the window for every row; the hit value is in range by lin3x93_route.hit_band23. *)
From L3 Require lin3e41_tow lin3e42_fast lin3e36_deb lin3e271_full lin3e288_class lin3e570_block lin3e570_slots lin3e573_land lin3e573_order lin3e579_speed lin3e580_sound lin3e581_paid lin3e581_range lin3e582_route lin3e584_row lin3e584_plan
 lin3e645_wide lin3e648_wide lin3e769_ready lin3e229_hit lin3x93_route lin3e772_chain lin3xx6_child lin3xx7_ad lin3xx7_cd lin3e272_gate lin3e270_range lin3e273_merge lin3e424_gate lin3e580_gate lin3e565_seed.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e19_cert lin3e36_deb.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e570_row lin3e565_seed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem all_edge n a j k Y : (0<=Y)%Z -> (15*Y+16<=44*4^Z.of_nat n)%Z ->
 lin3e580_sound.allGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))%N=true -> lin3e582_route.childReady n Y.
Proof.
 intros B T W. unfold lin3e580_sound.allGate,lin3e273_merge.gate in W. rewrite !orb_true_iff in W.
 destruct W as [[W|W]|W];[exact (lin3xx6_child.root_edge n a j k Y B T W)| |];
 intros P rho g H A R G E;subst n;destruct (debB_spec P (debB_all P ltac:(lia))) as (y & D & J).
 all:assert (U:(15*Z.to_N Y+16<=44*4^N.of_nat (S P))%N) by (apply N2Z.inj_le;rewrite N2Z.inj_add,!N2Z.inj_mul,Z2N.id by exact B;rewrite N2Z.inj_pow,nat_N_Z;exact T).
 all:assert (V:Z.of_N (Z.to_N Y)=(psi (FE (S P) tE) rho-Z.of_N g+(4*Z.of_nat (S P)+8))%Z) by (rewrite Z2N.id by exact B;symmetry;exact E).
 - exact (lin3e772_chain.frozen_child_margin P rho g _ y (Z.to_N Y) a j k A ltac:(lia) G D J V ltac:(lia) W).
 - destruct W as [W|W].
   + exact (lin3xx7_ad.ad_childE P rho g _ y (Z.to_N Y) a j k A ltac:(lia) G D J V U W).
   + exact (lin3xx7_cd.cd_childE P rho g _ y (Z.to_N Y) a j k A ltac:(lia) G D J V U W).
Qed.
Local Notation profile := lin3e584_row.profile.
(* what the window needs of the date t: enough steps at the speed of row 2+i.  room_two: 2k <= t gives it (the old premise);  room_floor: so does the floor 52 * 4^(k-7-i) <= t+6 of the real rows (lin3xw7_ready.floor52), for every k and i. *)
Definition dateRoom (k i t:nat) : Prop := 64*k<=8*2^S (S (S i))*(S t-S t/2).
Lemma room_two k i t : 2*k<=t -> dateRoom k i t.
Proof.
 intro T. unfold dateRoom. pose proof (Nat.Div0.mul_div_le (S t) 2) as Hf. assert (Sp:64<=8*2^S (S (S i))) by (cbn [Nat.pow];pose proof (Nat.pow_nonzero 2 i ltac:(lia));lia).
 assert (R:k<=S t-S t/2) by lia. pose proof (Nat.mul_le_mono _ _ _ _ Sp R). lia.
Qed.
Lemma room_pow m : 8*(m+7)<=20*2^(m+3).
Proof. induction m as [|m IH];[cbn;lia|]. replace (S m+3) with (S (m+3)) by lia. rewrite Nat.pow_succ_r'. lia. Qed.
Lemma room_floor k i t : i+7<=k -> 52*4^(k-7-i)<=t+6 -> dateRoom k i t.
Proof.
 intros I T. unfold dateRoom. set (e:=k-7-i) in *. pose proof (Nat.pow_nonzero 4 e ltac:(lia)) as N. pose proof (Nat.Div0.mul_div_le (S t) 2) as Hf.
 assert (R:20*4^e<=S t-S t/2) by lia. pose proof (room_pow (k-7)) as L. replace (k-7+7) with k in L by lia.
 assert (P:2^(k-7+3)<=2^S (S (S i))*4^e). { assert (E4:4^e=2^(2*e)) by (rewrite Nat.pow_mul_r;reflexivity). rewrite E4,<-Nat.pow_add_r. apply Nat.pow_le_mono_r;[discriminate|]. clear - I. subst e. lia. }
 pose proof (Nat.mul_le_mono_l _ _ (8*2^S (S (S i))) R). lia.
Qed.
Lemma window k i r t : 7<=k -> i+7<=k -> LvD (profile k i) -> rowFund (profile k i) r (S t) -> rowFund (profile k i) r (S (S t)) ->
 (0<=lin3e573_land.hitAt (profile k i) r t)%Z -> dateRoom k i t ->
 exists j,lin3e580_sound.allGate (2*S (dP (profile k i))+2) j j 0 (Z.to_N (lin3e573_land.hitAt (profile k i) r t) mod 4^N.of_nat (S j))%N=true.
Proof.
 intros K I D F G H T. destruct (lin3e645_wide.all_width k i K ltac:(lia)) as (A & B). cbv zeta in A,B.
 exists (lin3e581_range.childH k (lin3e584_row.rowIndex i)).
 refine (lin3e581_paid.paid_hit k (lin3e584_row.rowIndex i) (lin3e584_row.rowClass i) (lin3e270_range.span k (lin3e584_row.rowIndex i)) 0 0 0 r t ltac:(lia) ltac:(unfold lin3e584_row.rowIndex;lia) A B D F G H _).
 unfold lin3e581_range.childH,lin3e270_range.span,lin3e584_row.rowIndex,lin3e579_speed.speed.
 pose proof (Nat.pow_nonzero 2 (S (S (S i))) ltac:(lia)) as N. pose proof (Nat.Div0.mul_div_le (S t) 2) as Hf.
 unfold dateRoom in T. lia.
Qed.
Local Opaque lin3e584_row.profile lin3e570_row.rowPrice lin3e570_slots.feeAt.
Theorem slot_room k i r t (d:=profile k i) (x:=rowPrice d r (t+3)) : 7<=k -> i+7<=k -> (forall l,t<=l<t+3 -> rowFund d r l) -> (0<=lin3e573_order.capital d r)%Z -> dateRoom k i t ->
 (2*x<=11*4^Z.of_nat (dP d))%Z -> lin3e769_ready.slotReady (dP d) x (lin3e570_slots.feeAt d r t).
Proof.
 intros K I F Cp T C5. destruct (lin3e648_wide.profiles k i K ltac:(lia)) as (D & R & _). fold d in D,R.
 pose proof (lin3e288_class.max_width _ D) as M.
 destruct (lin3e570_block.price_bounds _ _ _ (F (S t) ltac:(lia))) as (B0 & B1). destruct (lin3e570_block.price_bounds _ _ _ (F (S (S t)) ltac:(lia))) as (C0 & C1).
 assert (O:(rowPrice d r (S t)<=x)%Z).
 { pose proof (lin3e573_order.mark_order d r (S t) (S t/2) (t+3) ((t+3)/2) D Cp) as H. unfold x. Local Transparent lin3e570_row.rowPrice.
   apply H;[apply Nat.Div0.div_le_upper_bound;lia|apply Nat.Div0.div_le_upper_bound;lia|lia|apply Nat.Div0.div_le_mono;lia]. }
 Local Opaque lin3e570_row.rowPrice.
 assert (E:lin3e229_hit.hitValue (dP d) x (Z.of_N (lin3e570_slots.feeAt d r t))=lin3e229_hit.hitY (dP d) (rowPrice d r (S t)) (rowPrice d r (S (S t))) x).
 { Local Transparent lin3e570_slots.feeAt. unfold lin3e570_slots.feeAt. rewrite (lin3e271_full.train_price d _ _ D B0 C0). exact (lin3e229_hit.hit_closed _ _ _ _ (proj1 R)). }
 Local Opaque lin3e570_slots.feeAt.
 assert (A8:(16<=4^Z.of_nat (dP d))%Z) by (change 16%Z with (4^2)%Z;apply Z.pow_le_mono_r;[lia|pose proof (proj1 (proj1 R));lia]).
 assert (Bd:(1024*4^Z.of_nat (dP d)*x+256*4^Z.of_nat (dP d)+8<=5888*(4^Z.of_nat (dP d)*4^Z.of_nat (dP d)))%Z).
 { clear - C5 A8. revert C5 A8. generalize x (4^Z.of_nat (dP d))%Z. intros p A C Q. pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) C). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) Q). lia. }
 destruct (lin3x93_route.hit_band23 (dP d) _ _ x (proj1 R) B0 ltac:(lia) C0 ltac:(lia) O Bd) as (L & U).
 rewrite <-E in L,U. change (lin3e229_hit.hitValue (dP d) x (Z.of_N (lin3e570_slots.feeAt d r t))) with (lin3e573_land.hitAt d r t) in L,U.
 assert (H0:(0<=lin3e573_land.hitAt d r t)%Z) by lia.
 destruct (window k i r t K I D (F (S t) ltac:(lia)) (F (S (S t)) ltac:(lia)) H0 T) as (j & W).
 unfold lin3e769_ready.slotReady. change (lin3e229_hit.hitValue (dP d) x (Z.of_N (lin3e570_slots.feeAt d r t))) with (lin3e573_land.hitAt d r t).
 apply (all_edge _ j j 0 _ H0);[|exact W]. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (2*S (dP d)+2)) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem slot_up k i r t (d:=profile k i) (x:=rowPrice d r (t+3)) : 7<=k -> i+7<=k -> (forall l,t<=l<t+3 -> rowFund d r l) -> (0<=lin3e573_order.capital d r)%Z -> 2*k<=t ->
 (2*x<=11*4^Z.of_nat (dP d))%Z -> lin3e769_ready.slotReady (dP d) x (lin3e570_slots.feeAt d r t).
Proof. intros K I F Cp T. exact (slot_room k i r t K I F Cp (room_two k i t T)). Qed.
