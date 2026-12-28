(* 24 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e0_to_e0_fastphi e107_to_e472_return e111_conv_to_int e126_to_e402_gate e131_to_f79_base e134_to_i06_rear
 e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf
 e27_to_e38_up e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow
 e445_to_i49_final e478_to_e478_gen e495_to_e498_short e516_to_e581_gate e51_to_e107_sweep e540_to_e559_prefix e556_to_i44_tape e741_to_v07_marg
 e77_to_e98_inst e84_to_e734_frozen e9_to_e16_pi f10_to_f10_stage h17_to_x17_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e738_exact.
Import List lin3r_rules lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3e570_row lin3e570_lift lin3e630_seed lin3e583_pass lin3e551_read
 lin3e257_forget lin3e636_ports lin3e640_stop lin3e729_quiet lin3e570_slots.
Local Opaque payBand keptAt rowIn.
Definition exactTen d r h z :=
 visible z=advanceFields d r (h+4) (6-h) ((h+4)/2,keptAt d r h,None,None).
Theorem saved_block d r h p R v z c A :
 let P:=dP d in let C:=Pnx P in
 RegA P -> RegA C -> 3<=h<=5 -> h mod 2=1 ->
 20<=p -> p+6<=S C -> payBand p (S C) v -> lastPrices d r h ->
 emptySlots d r h (N.of_nat v) z [] ->
 flatVisits P (rowIn d r) 10 A -> A R h z c ->
 exists dst w,c -[tm]->+ dst /\ A R 10 w dst /\ atTen d r h v w /\ exactTen d r h w.
Proof.
 intros P C RP RC H M U L Band [F B] E Flat Start.
 destruct (paid_block d r h v p z RP RC U L Band F M E)
    as (s & First & (P0 & Vis & Tl) & Seed & Gap & Fail).
 assert (J:phaseR (visible s)=0) by (rewrite Vis;reflexivity).
 destruct (quiet_exact d r (h+4) (6-h) s (fun i I=>B i ltac:(lia)) P0 ltac:(lia))
   as (w & Rest & Out & T & Fields).
 pose proof (route_join _ _ _ 4 (6-h) _ _ _ _ _ _ _ _ _ First Rest) as Run.
 destruct (Flat R h z c (4+(6-h)) false 0 w ltac:(lia) ltac:(lia) Start Run) as (dst & Move & End).
 replace (h+4+(6-h)) with 10 in Out by lia.
 replace (h+(4+(6-h))) with 10 in End by lia.
 rewrite Vis in Fields.
 exists dst,w. split;[exact Move|]. split;[exact End|]. split;[|exact Fields].
 split;[exact Out|]. split.
 - rewrite Fields. assert (O:h=3 \/ h=5) by (pose proof (Nat.div_mod h 2 ltac:(lia));lia). destruct O as [->| ->];reflexivity.
 - exact (conj (eq_trans T Tl) (conj Seed (conj Gap Fail))).
Qed.
End lin3e738_exact.

Module lin3e735_band.
Import lin3b1_jump lin3e0_fastphi lin3e20_zone lin3e35_hcr lin3e51_wakef lin3e105_skel lin3e123_chk lin3e123_tg lin3e723_intro lin3e724_save lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma spare_cost P :
 (128<=P)%nat -> let p:=(2*P+3)%nat in
 p4 p<=Z.of_N (6*LpN p)<=Z.of_N (bneed p) /\
 2*Z.of_N (bneed p)<=p4 (Pnx P).
Proof.
 intros L p.
 rewrite bneed_Z,N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6.
 pose proof (pow4_L p) as E. rewrite <-p4_eq,p4S' in E.
 assert (U:2*(Z.of_nat p+2)<=p4 p).
 { pose proof (pow4_grow p ltac:(unfold p;lia)).
   pose proof (Z.pow_le_mono_r  (Z.of_nat p+2) 1 4 ltac:(lia) ltac:(lia)).
   change (2^43) with 8796093022208 in *. rewrite Z.pow_1_r in *. lia. }
 assert (C:64*p4 p<=p4 (Pnx P)).
 { change 64 with (4^3). rewrite !p4_eq,<-Z.pow_add_r by lia.
   apply Z.pow_le_mono_r;unfold Pnx,p;lia. }
 lia.
Qed.
Lemma full_cost P g :
 (128<=P)%nat -> (P mod 4=0)%nat -> priceB P g -> residueB P g=3%nat ->
 let p:=(2*P+3)%nat in
 (bneed p<=g)%N /\ p4 p<=Z.of_N (g-bneed p)<=64*p4 (Pnx P) /\ rN (g-bneed p)%N=3%nat.
Proof.
 intros L D A B p. destruct (spare_cost P L) as [[U V] H]. fold p in U,V,H.
 destruct (cost_frozen P D) as [F T]. unfold priceB in A.
 assert (J:Z.of_N (frozenCost P)<=Z.of_N (bneed p)).
 { unfold frozenCost. fold p. rewrite bneed_Z,bneedV_Z by (unfold p;lia).
   assert (Z0:Z.of_N (LpF (p-1))<=Z.of_N (LpF p)).
   { rewrite !LpF_eq. pose proof (pow4_L (p-1)). pose proof (pow4_L p).
     pose proof (Z.pow_le_mono_r 4 (Z.of_nat (S (p-1))) (Z.of_nat (S p)) ltac:(clear;lia) ltac:(clear - L p;lia)). lia. }
   lia. }
 split;[lia|]. split;[lia|].
 assert (I:Z.of_N (bneed p) mod 4=0).
 { rewrite bneed_Z. apply Nat.mod_divide in D;[|lia]. destruct D as [v D].
   unfold p. lia. }
 unfold residueB,rN in *. apply (f_equal Z.of_nat) in B. apply Nat2Z.inj.
 rewrite N_nat_Z,N2Z.inj_mod in B|-*. change (Z.of_N 4) with 4 in B|-*. lia.
Qed.
End lin3e735_band.

Module lin3e735_full.
Import lin3e20_zone lin3e111_marg lin3e707_cost lin3e714_train lin3e131_foldw lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 BQ.
Lemma long_price P q :
 128<=P -> q<=limit P ->
 let p:=2*P+3 in
 (BQ q<=p4 p /\ BQ (q+p)<=p4 p)%Z /\ q+p<=limit (Pnx P).
Proof.
 intros L U p.
 assert (A:q+p<=limit p) by (unfold limit,p in *;rewrite !Nat.pow_2_r in *;nia).
 split.
 - split;apply small_cost;[unfold p;lia|unfold limit in A;lia|unfold p;lia|exact A].
 - unfold limit,Pnx,p in *. rewrite !Nat.pow_2_r in *. nia.
Qed.
End lin3e735_full.

Module lin3e735_fee.
Import lin3e9_unit lin3e20_zone lin3e42_fast lin3e105_skel lin3e722_place lin3e27_merge lin3e38_sz lin3e722_cap lin3e722_gap lin3e722_price lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Definition middleFee P x := Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true).
Lemma middle_price P x :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P x -> priceA P (middleFee P x).
Proof.
 intros R D [B [U M]]. pose proof (proj1 R) as H.
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as T.
 pose proof (paid_space P ltac:(pose proof (proj1 H);lia)) as C.
 rewrite p4_eq in C. unfold priceA,middleFee.
 set (A:=4^Z.of_nat P) in *.
 assert (J:A<=(128*A+1)*x+OGc (S P) (KR P) true<=p4 (Pnx P)) by nia.
 split.
 - rewrite Z2N.id by lia. rewrite p4_eq. exact J.
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   change (Z.of_N 4) with 4. replace ((128*A+1)*x) with (128*(A*x)+x) by ring. lia.
Qed.
Local Open Scope nat_scope.
End lin3e735_fee.

Module lin3e735_only.
Import lin3e41_tow lin3e570_row lin3e570_slots lin3e729_quiet lin3e735_fee lin3e136_foldv lin3e93_sweep.
Lemma just_two d r h G :
 h mod 4=1 ->
 advanceFields d r h 2 (h/2,G,None,None)=
 (S (h/2),middleFee (dP d) (rowPrice d r (S h)),None,Some (savedAt d r h G)).
Proof.
 intro D. assert (N:S h/2=S (h/2)).
 { pose proof (Nat.div_mod h 4 ltac:(lia)).
   pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
   pose proof (Nat.div_mod (S h) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S h) 2 ltac:(lia)). lia. }
 unfold savedAt,rowPrice. rewrite N. reflexivity.
Qed.
End lin3e735_only.

Module lin3e735_read.
Import lin3r_rules lin3e9_unit lin3e42_fast lin3e41_tow lin3e38_sz.
Lemma marker_room d :
 RegA (dP d) -> (4*dM d<=4^Z.of_nat (dP d))%Z -> (dM d<=AP (dP d))%Z.
Proof.
 intros [L _] D. rewrite (AP_R _ L).
 pose proof (A_big _ L). pose proof (L_A _ L). pose proof (n_A _ L). lia.
Qed.
End lin3e735_read.

Module lin3f23_read.
Import lin3b1_jump lin3e105_skel lin3e714_reserve lin3e714_train lin3e131_foldw lin3e136_foldv lin3e111_marg lin3f10_guard lin3e714_step lin3e707_cost
 lin3e35_hcr lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 BQ.
Lemma lift_any r X a k h q b s :
 rOK r -> (0<=X)%Z -> a+35+Z.to_nat (r-536870912)<=q ->
 margin r X k h q b s -> margin (r+1) (p4 a) k h q b s.
Proof.
 intros (R0 & _) X0 Room. apply (lin3xs6_rel.liftF_R r X (p4 a) k h q b s R0 X0).
 - rewrite p4_eq. apply Z.pow_nonneg;lia.
 - apply lin3xs6_rel.liftR_ok. lia.
Qed.
Lemma upper_room P q :
 let p:=2*P+3 in 128<=P -> q<=limit (2*P+1) ->
 (BQ q<=Z.of_N (6*LpN p))%Z /\ (Z.of_N (6*LpN p)+40<=32*p4 (2*P+4))%Z /\
 (BQ q<=p4 (2*P+4))%Z.
Proof.
 intros p L Q. pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 pose proof (pow4_L p) as E. rewrite <-p4_eq in E.
 replace (S p) with (2*P+4) in E by (unfold p;lia).
 replace (2*P+4) with (S (S (S (2*P+1)))) in * by lia. rewrite !p4S' in *.
 rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia.
Qed.
(* Two parts of every fee and every pair of the bottom: the train sixGap P::dtsN P read from the state KV, and a payment y after a train, with the credit lifted to a higher place Q. *)
Import lin3e0_fastphi lin3e17_val lin3e51_sweepv lin3e525_tick lin3e707_train.
Lemma six_from_V r P h q s :
 rOK r -> 128<=P -> 64<=q -> q+P<=limit P -> margin r (p4 P) KV h q 3 s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ margin r (p4 P) KE h (q+P) 2 d.
Proof.
 intros R0 L Q U H. pose proof (big_price P L) as Y. pose proof (small_cost P q L ltac:(unfold limit in U;lia)) as S0.
 assert (Ga:(p4 P<=Z.of_N (sixGap P))%Z).
 { unfold sixGap. rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z. pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E. lia. }
 destruct (lin3i05_turn.turn_v r (p4 P) h q s (sixGap P) R0 Y Q H ltac:(lia) (proj2 (six_bound P P (le_n _)))) as (a & E & V).
 unfold sixGap in V. rewrite lin3e111_int.six_res in V. fold (sixGap P) in E.
 destruct (scale_six r P KE h P ltac:(unfold rOK in R0;lia) L ltac:(discriminate) (le_n _) q a Q U V) as (d & T & M).
 exists d. split;[cbn [vtrain];rewrite E;exact T|exact M].
Qed.
(* the train of the place P from either arrival: KE at q or KV one later *)
Lemma six_arrive r P h q s : rOK r -> 128<=P -> 64<=q -> q+P+1<=limit P -> margin r (p4 P) KE h q 3 s \/ margin r (p4 P) KV h (S q) 3 s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ margin r (p4 P) KE h (q+P+1) 2 d.
Proof.
 intros R0 L Q U [H|H];[exact (lin3f17_item.paid_train r KE h ltac:(unfold rOK in R0;lia) ltac:(discriminate) P q s L Q U H)|].
 replace (q+P+1) with (S q+P) by lia. exact (six_from_V r P h (S q) s R0 L ltac:(lia) ltac:(lia) H).
Qed.
Lemma unit_end mg P Q k h w k' h' w' a y s :
 rOK mg -> 128<=P -> P<=Q -> Z.to_nat (mg-536870912)+(Q+35)<=w -> w<=limit P -> k<>KV ->
 (p4 P<=Z.of_N y)%Z \/ (BQ w<=Z.of_N y)%Z -> (Z.of_N y<=64*p4 Q)%Z -> kend (k,h,w,2) true (rN y)=Some (k',h',w',rN y) ->
 vtrain s (sixGap P::dtsN P)=Some a -> margin mg (p4 P) k h w 2 a ->
 exists b,vobj s (OA (sixGap P::dtsN P) y)=Some b /\ margin (mg+1) (p4 Q) k' h' w' (rN y) b.
Proof.
 intros R0 L LQ W U K Fl Fu E Tr Va. pose proof (small_cost P w L U) as S0. pose proof (big_price P L) as Y.
 assert (Mono:(p4 P<=p4 Q)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 destruct (bank_end (mg+1) (p4 Q) k h w a y k' h' w' ltac:(unfold rOK in R0;lia) ltac:(lia) ltac:(lia) ltac:(lia) K
   (lift_any mg (p4 P) Q k h w 2 a R0 ltac:(lia) ltac:(lia) Va) ltac:(lia) Fu E) as (b & O & F).
 exists b. split;[cbn [vobj];rewrite Tr;exact O|exact F].
Qed.
End lin3f23_read.

Module lin3f31_pair.
Import lin3e17_val lin3e20_zone lin3e51_sweepv lin3e111_marg lin3e525_tick lin3e707_cost lin3e714_reserve lin3e51_wakef lin3e731_render lin3e136_foldv
 lin3e131_foldw lin3f10_guard lin3e714_train lin3e105_skel lin3f14_frozen lin3f17_item lin3f23_read lin3f27_link lin3e93_sweep.
Local Opaque p4 BQ.
Definition feeOK1 P y :=
 (forall q,q<=limit P -> (BQ q<=Z.of_N y)%Z) /\ (Z.of_N y<=64*p4 (2*P+6))%Z /\ rN y=1.
Lemma p4_le a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma fee_small P y :
 128<=P -> (p4 P<=Z.of_N y<=p4 (2*P+6))%Z -> rN y=1 -> feeOK1 P y.
Proof.
 intros L [A B] R. split;[|split;[|exact R]].
 - intros q Q. pose proof (lin3e707_cost.small_cost P q L ltac:(unfold limit in Q;lia)). lia.
 - pose proof (p4_nonneg (2*P+6)). lia.
Qed.
(* Record the head on the KE side. The K1 head faces the other way.
   Only a K1 entry spends that bit here, and the next word pays it back. *)
Definition feeWidth h fr q := match fr with F1=>q-h | _=>q end.
Lemma bottom_unit1 mg P fr h y q s : h<=1 ->
 rOK mg -> 128<=P -> fr<>FV -> feeOK1 P y -> Z.to_nat (mg-536870912)+(P+40)<=q -> q+P+4<=limit P ->
 margin mg (p4 P) (fK fr) (headDigit fr h) q 3 s ->
 exists e,vobj s (OA (sixGap P::dtsN P) y)=Some e /\
  margin (mg+1) (p4 (2*P+6)) (match fr with FE=>KV | _=>KE end) h (feeWidth h fr (q+P+4)) 1 e.
Proof.
 intros Hh R0 L J (Fl & Fu & Fr) Q Lim H.
 destruct (lin3f17_item.paid_train mg (fK fr) (headDigit fr h) ltac:(unfold rOK in R0;lia) ltac:(destruct fr;try discriminate;congruence) P q s L ltac:(lia) ltac:(lia) H) as (a & Tr & Va).
 destruct (lin3f23_read.unit_end mg P (2*P+6) (fK fr) (headDigit fr h) (q+P+1) (match fr with FE=>KV | _=>KE end) h (feeWidth h fr (q+P+4)) a y s R0 L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(destruct fr;try discriminate;congruence)
   (or_intror (Fl (q+P+1) ltac:(lia))) Fu ltac:(rewrite Fr;destruct fr;[| |contradiction];
     destruct h as [|[|h]];try lia;cbn [fK headDigit feeWidth kend flipH Nat.sub Nat.eqb Nat.ltb Nat.leb orb];do 3 f_equal;lia) Tr Va) as (b & O & F).
 rewrite Fr in F. exists b. exact (conj O F).
Qed.
Lemma word_one r P h q s g : h<=1 ->
 let p:=2*P+3 in
 rOK r -> rOK (r+1) -> 128<=P -> Z.to_nat (r-536870912)+(Pnx P+35)<=q+h+p -> q+h+p<=limit (2*P+1) -> 64<=q ->
 bchk p g=true -> (BQ (q+h+p)<=Z.of_N (g-bneed p)<=64*p4 (Pnx P))%Z ->
 margin r (p4 (2*P+6)) KE h q 1 s ->
 exists b,vitemV s (Bword P g)=Some b /\
  margin (r+1) (p4 (Pnx P)) K1 (1-h) (q+h+p+2) (rN (g-bneed p)) b.
Proof.
 intros Hh p R0 R1 L Q U Q64 Chk Gp H. destruct (upper_room P q L ltac:(unfold p in U;lia)) as (Rm & Sc & _). pose proof (p4_le (2*P+4) (2*P+6) ltac:(lia)) as Mn. pose proof (limit_mono (2*P+1) (2*P+6) ltac:(lia)) as Lm.
 pose proof (frozen_E r (2*P+6) P true h q 1 s g (r+1)%Z (p4 (Pnx P))) as T. cbv zeta in T.
 apply T;auto;fold p;try lia;[unfold Pnx,p in *;lia|unfold p;lia|]. right. split;[reflexivity|]. split;[apply big_price;unfold Pnx;lia|]. apply lin3xs6_rel.liftR_ok. lia.
Qed.
End lin3f31_pair.

Module lin3f50_ten.
Import List lin3e570_slots lin3e41_tow lin3e20_zone lin3e737_slots lin3e734_prices lin3e738_exact lin3e640_stop lin3e725_tag lin3e594_prefix lin3e551_read
 lin3e34_tr lin3e11_inv lin3e525_tick lin3e572_start.
Lemma ten_form d r v w :
 let P:=dP d in let C:=Pnx P in
 atTen d r 3 v w -> exactTen d r 3 w ->
 w=(passGaps d r 10 5++[sixGap P],Some (feeAt d r 7),Some (savedAt d r 7 (keptAt d r 3)))
   ::singleton C (sentAt d r 3 (N.of_nat v)).
Proof.
 intros P C (((Rec & _) & _) & _ & Tl & _) Ex.
 destruct Rec as (rs & G & a & b & t & -> & _ & Led & _).
 unfold exactTen in Ex. change (6-3) with 3 in Ex. rewrite (odd_quiet d r 3 eq_refl) in Ex.
 cbn [tl] in Tl. subst t.
 unfold lvOf,visible in Ex. rewrite last_last,length_app in Ex. cbn [length] in Ex.
 unfold gapsOf in Ex. rewrite length_map in Ex.
 injection Ex as E1 E2 E3 E4. subst G a b.
 assert (L:length rs=5) by (change ((3+4+3)/2) with 5 in E1;lia).
 rewrite L in Led. unfold lvOf,passGaps,saved. rewrite <-Led. reflexivity.
Qed.
Lemma ten_window d r :
 plainRow d r -> (4*dM d<=4^Z.of_nat (dP d))%Z -> lastPrices d r 3 -> paidWindow d r 3.
Proof.
 intros A M [[F _] V]. apply paid_window;[exact A|exact M|].
 intros i I. destruct (lt_dec i 7);[apply F|apply V];lia.
Qed.
End lin3f50_ten.

Module lin3i13_top.
(* A contact at the tenth visit. Keep the prices themselves until
   the type of front is known. The lower row fixes u at level 4. *)
Import List lin3e20_zone lin3e41_tow lin3e42_fast lin3e626_kind lin3e640_stop lin3e93_sweep.
Definition contact P w u : Prop := let C:=Pnx P in
 exists gs yy g,w=(gs++[lin3e525_tick.sixGap P],Some yy,Some g)::lin3e572_start.singleton C u /\
 length gs=5 /\ Forall (lin3e715_saved.taggedGap P) gs /\ lin3e737_ramp.smallFee P yy /\
 lin3e723_intro.priceB P g /\ RegA P /\ lin3e723_intro.residueB P g=3 /\
 lin3e739_pay.looseBand C (Z.to_N (u-lin3e227_upper.tollL C)).
Definition holdAt P w := exists u,contact P w u.

Lemma contact_ten d r p v w :
 let P:=dP d in let C:=Pnx P in
 let y:=lin3e570_slots.feeAt d r 7 in
 let g:=lin3e570_slots.savedAt d r 7 (lin3e570_slots.keptAt d r 3) in
 RegA P -> 20<=p -> payBand p (S C) v -> atTen d r 3 v w -> lin3e738_exact.exactTen d r 3 w ->
 lin3e630_seed.fourFund d r 3 -> lin3e725_tag.pricesFit d r 10 5 ->
 lin3e737_ramp.smallFee P y -> lin3e723_intro.priceB P g -> lin3e723_intro.residueB P g=3 ->
 contact P w (lin3e570_slots.sentAt d r 3 (N.of_nat v)).
Proof.
 intros P C y g R L Band Ten Ex FF (Len & Gs) Sm Pb Rb.
 do 3 eexists. split;[exact (lin3f50_ten.ten_form d r v w Ten Ex)|].
 split;[exact Len|]. split;[exact Gs|]. split;[exact Sm|]. split;[exact Pb|]. split;[exact R|]. split;[exact Rb|].
 destruct Ten as (_ & _ & _ & NS & _).
 exact (lin3e739_lower.paid_loose d r 3 v p R L Band FF NS).
Qed.

Theorem contact_prices d r p v w :
 let P:=dP d in let C:=Pnx P in
 RegA P -> lin3e725_tag.plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z ->
 20<=p -> payBand p (S C) v ->
 atTen d r 3 v w -> lin3e738_exact.exactTen d r 3 w -> lastPrices d r 3 ->
 contact P w (lin3e570_slots.sentAt d r 3 (N.of_nat v)).
Proof.
 intros P C R A M L Band Ten Ex LP.
 pose proof (lin3f50_ten.ten_window d r A M LP) as Pay. pose proof (proj1 (proj2 A)) as M4.
 destruct (lin3e734_prices.from_previous d r 3 R M4 Pay) as ((FA & FR) & Pb & Rb).
 change (3+4) with 7 in FA,FR,Pb,Rb.
 pose proof (lin3e737_size.small_charge P _ _ R M4 (Pay 8 ltac:(lia)) (Pay 9 ltac:(lia))) as SC.
 refine (contact_ten d r p v w R L Band Ten Ex (proj1 LP) _ _ Pb Rb).
 - exact (lin3e735_train.original_prices d r 10 A ltac:(lia) (lin3e735_read.marker_room d R M) (proj2 LP 9 ltac:(lia))).
 - exact (conj (conj (proj1 FA) SC) FR).
Qed.

Theorem top_pin d r s p v w :
 let P:=dP d in let C:=Pnx P in
 RegA P -> lin3e725_tag.plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z ->
 lin3e628_ratio.stableSize s p (S C) -> payBand p (S C) v ->
 atTen d r 3 v w -> lin3e738_exact.exactTen d r 3 w -> lastPrices d r 3 ->
 contact P w (lin3e570_slots.sentAt d r 3 (N.of_nat v)).
Proof.
 intros P C R A M St. exact (contact_prices d r p v w R A M (proj1 (proj2 St))).
Qed.
End lin3i13_top.

Module lin3v04_frozen.
Import lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_sweep lin3e714_reserve lin3e714_train lin3e126_foldz lin3e131_foldw
 lin3e731_render lin3e131_tgw lin3e136_foldv lin3e111_marg lin3f10_guard lin3e93_sweep lin3e714_step lin3e734_hold.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 BQ.
Definition end_false_k r X h q s g (R:rOK r) := end_K1 r X h q s g (proj1 R).
Theorem wake_step r X h q p s g : (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z -> bchk p g=true -> margin r X K1 h q 1 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\ margin r X K1 (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R A Q L U G F. destruct (open_any _ _ _ _ _ _ _ R A (or_introl Q) F) as (Hd & I & m & -> & Len & J & Fi & M & B & D).
 assert (Y:bres I=1) by (unfold bokP in J;lia). destruct (frz1F_mg Hd q I p m ltac:(lia) M B L Y) as (a & E & H & Z0). exists a. unfold vfrzW,pW,bnW,isW. rewrite Y,G. cbn [Nat.eqb].
 split;[exact E|]. split;[reflexivity|]. split;[reflexivity|]. split;[pose proof (frz1F_sk _ _ _ _ _ E Y) as T;rewrite Len in T;exact T|shut H].
Qed.
Lemma frozen_k r X h q p s g c : rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 bchk p g=true -> c=3 \/ c=5 -> margin r X K1 h q c s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\ margin r X K1 (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros (R & _) A Q L U G Cc F. destruct s as [[[j Hd] v] I]. destruct F as ((-> & Len & -> & J) & N). assert (B13:bres I=1 \/ bres I=3) by (unfold bokP in J;lia). destruct B13 as [B1|B3].
 - apply (wake_step r X h q p _ g R A Q L U G). split;[repeat split;[exact Len|left;lia]|exact N].
 - destruct (frozen_any r X K1 h q 3 p (K1,Hd,q,I) g _ R A Q (conj (conj eq_refl (conj Len (conj eq_refl (or_introl (conj (le_n 4) B3))))) N) L U G eq_refl) as (a & E & H).
   exists a. unfold vfrzW,pW,bnW,isW,pZ,bnZ,vfrzZ,isZ,pX,bnX. rewrite B3. cbn [Nat.eqb kOf isV]. exact (conj E (conj eq_refl (conj eq_refl H))).
Qed.
(* the same word read from K1 at an odd residue *)
Lemma frozen_k1 r X h q p s g c : rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z -> bchk p g=true -> c=1 \/ c=3 \/ c=5 -> margin r X K1 h q c s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\ margin r X K1 (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof. intros R A Q L U G [->|Cc] F;[exact (wake_step r X h q p s g (proj1 R) A Q L U G F)|exact (frozen_k r X h q p s g c R A Q L U G Cc F)]. Qed.
Theorem frozen_K r P Pw h q c s g : let p:=2*Pw+3 in h<=1 -> rOK r -> 128<=P -> p<=P -> 64<=q -> q+h+p<=limit P -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> bchk p g=true ->
 (BQ (q+h+p)<=Z.of_N (g-bneed p)<=64*p4 P)%Z -> c=1 \/ c=3 \/ c=5 -> margin r (p4 P) K1 h q c s ->
 exists a,vitemV s (Bword Pw g)=Some a /\ margin r (p4 P) KV (1-h) (q+h+p+3) (rN (g-bneed p)) a.
Proof.
 intros p H1 R0 L J Q U Rm Sc G Gp Cc H. pose proof (big_price _ L) as X.
 destruct (frozen_k1 r _ h q p s g c R0 X Q Rm Sc G Cc H) as (a & Eq & Pw' & Bw & Next).
 assert (N1:margin r (p4 P) K1 (1-h) (q+h) 0 a) by (destruct h as [|[|h]];[| |lia];cbn [flipH Nat.eqb Nat.sub] in *;[rewrite Nat.add_0_r|rewrite Nat.add_1_r];exact Next).
 destruct (pay_train r P K1 (1-h) (q+h) 0 a p (proj1 R0) L ltac:(discriminate) ltac:(unfold p in *;lia) ltac:(lia) (N2Z.is_nonneg _) N1) as (d & V & Last).
 destruct (end_false_k r _ (1-h) (q+h+p) d (g-bneed p)%N R0 X ltac:(lia) Gp Last) as (y & O & End).
 exists y. split;[|exact End]. cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw',Bw,V. exact O.
Qed.
End lin3v04_frozen.

Module lin3f31_ten.
(* Five tagged gaps precede the final pair. An FV front spends one gap
   to reach FE and the pair leaves two fewer units than at F1. *)
Import List lin3e20_zone lin3f10_guard lin3f27_link lin3e714_train.
Definition tenGuard1 (mg:Z) D (w:list lev) lo hi yhi (fr:front) : Prop :=
 let C:=Pnx D in
 lin3i13_top.holdAt D w /\
 rOK mg /\ rOK (mg+3) /\ 128<=D /\ 64<=lo /\
 Z.to_nat (mg-536870912)+(D+40)+(match fr with FE=>1 | F1=>0 | FV=>2 end)<=lo+5 /\
 hi+5+3*D+12<=limit D /\ hi+5+3*D+C+10<=limit C /\ hi+5+3*D+C+13<=yhi.
End lin3f31_ten.

Module lin3e724_origin.
Import List lin3e20_zone lin3e35_kap lin3e42_fast lin3e223_place lin3e257_div lin3e271_full lin3e722_price lin3e27_geo lin3e38_k2 lin3e39_link
 lin3e259_index lin3e504_hist lin3e530_ledger lin3e548_cut lin3e549_four lin3e549_bounds lin3e549_second lin3e724_tok.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lam2 kap2K lin3h15_e504_hist.due token train_cost.
Lemma preceding k C v j :
 4<=k -> lin3e548_cut.firstOver k C -> 2<=v -> v<C -> j=markerAt 2 v ->
 earlyPrice (upperP k) (passAt lam2 (kap2K k) (due k 0) v j).
Proof.
 intros K F L U ->. unfold passAt. rewrite starting_at by lia.
 exact (earlier k C v K F L U).
Qed.
Local Transparent lam2.
Lemma lam2_min : (2<=lam2)%Z.
Proof. unfold lam2;lia. Qed.
Local Opaque lam2.
Theorem return_price k C u :
 4<=k -> lin3e548_cut.firstOver k C -> 4*u+7<C ->
 richToken (upperP k) (normalGap k u).
Proof.
 intros K F V. set (q:=4*u+3). set (j:=2*u+1).
 destruct (cycle_payments lam2 (kap2K k) (due k 0) lam2_min
   q j ltac:(unfold q,j;lia)) as (_ & B & D & X & _).
 set (v:=passAt lam2 (kap2K k) (due k 0) q j) in *.
 change (richToken (upperP k)
   (token (upperP k) (rdG lam2 (kap2K k) v)
     (train_cost (upperP k) (rbG lam2 (kap2K k) v) (rcG lam2 (kap2K k) v))-2)).
 rewrite <-B,<-D,<-X. apply returned_band.
 - exact (regA_PL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=0);unfold q,j;lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=1);unfold q,j;lia.
 - eapply preceding;[exact K|exact F|unfold q;lia|unfold q;lia|].
   unfold markerAt. rewrite Nat.sub_diag,Nat.add_0_l. apply Nat.div_unique with (r:=0);unfold q,j;lia.
Qed.
End lin3e724_origin.

Module lin3i09_fee.
Import lin3e729_caller lin3e729_quiet lin3e565_seed lin3e565_tail lin3e566_stream.
Lemma third_len j a : a<4 -> thirdLength (thirdDate j+a)=j.
Proof.
 intro A. unfold thirdLength,thirdDate. replace (9+4*j+a-9) with (a+j*4) by lia.
 rewrite Nat.div_add by lia. rewrite (Nat.div_small a 4 A). reflexivity.
Qed.
Local Transparent returnFields.
Lemma fields_at d r j a : a<4 ->
 returnFields d r (thirdDate j+a)=advanceFields d r (thirdDate j) a (thirdDate j/2,rowGap d r j,None,None).
Proof.
 intro A. unfold returnFields. cbv zeta. rewrite (third_len j a A).
 replace (thirdDate j+a-thirdDate j) with a by lia. reflexivity.
Qed.
Theorem fields_none d r j : returnFields d r (thirdDate j)=(thirdDate j/2,rowGap d r j,None,None).
Proof.
 pose proof (fields_at d r j 0 ltac:(lia)) as H. rewrite Nat.add_0_r in H. exact H.
Qed.

(* The same recurrence gives the two nonempty rear fields.
   The third step only adds the fee in front of the saved amount. *)
Theorem fields_word d r j : let h:=thirdDate j in
 returnFields d r (h+2)=(S (h/2),lin3h24_two.ownOf (lin3e41_tow.dP d)
   (lin3e570_row.rowPrice d r (S h)),None,Some (lin3e570_slots.savedAt d r h (rowGap d r j))).
Proof.
 intro h. unfold h. rewrite (fields_at d r j 2 ltac:(lia)).
 apply lin3e735_only.just_two. unfold thirdDate. rewrite Nat.add_mod by lia.
 replace (4*j) with (j*4) by lia. now rewrite Nat.mod_mul by lia.
Qed.
Theorem fields_pair d r j : let h:=thirdDate j in
 returnFields d r (h+3)=((h+3)/2,lin3e525_tick.sixGap (lin3e41_tow.dP d),
   Some (lin3e570_slots.feeAt d r h),Some (lin3e570_slots.savedAt d r h (rowGap d r j))).
Proof.
 intro h. unfold h. rewrite (fields_at d r j 3 ltac:(lia)).
 apply lin3e570_slots.odd_slots. unfold thirdDate. rewrite Nat.add_mod by lia.
 replace (4*j) with (2*j*2) by lia. now rewrite Nat.mod_mul by lia.
Qed.
End lin3i09_fee.

Module lin3i09_slots.
Import lin3e20_zone lin3e35_kap lin3e41_tow lin3e223_place lin3e257_measured lin3e27_geo lin3e720_land lin3e722_price lin3e724_origin lin3e724_tok
 lin3e724_save lin3e735_fee lin3e551_gap lin3e668_law lin3e257_forget lin3e257_gate lin3e257_budget lin3e42_fast lin3e548_cut lin3e288_reserve
 lin3e504_hist lin3e549_second lin3e259_index.
Local Opaque lam2.
Lemma word_guard (P n:nat) (G:N) (a b:Z) :
 RegA P -> P mod 4=0 -> earlyPrice P a -> earlyPrice P b -> richToken P (Z.of_N G) ->
 lin3h99_word.botGuardW P lin3f27_link.FE (n,middleFee P b,None,Some (save P G a b)).
Proof.
 intros R D A B Zr. unfold lin3h99_word.botGuardW.
 pose proof (saved_price P a b (Z.of_N G) R D A B Zr) as S0. cbv zeta in S0.
 rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[exact D|].
 split;[exact (middle_price P b R D B)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
Lemma two_next d r r' (n:nat) (G:N) :
 localNext d r' (localNext d r (n,G,None,None))=
 (S n,middleFee (dP d) (outR d r' (S n)),None,Some (save (dP d) G (outR d r n) (outR d r' (S n)))).
Proof. reflexivity. Qed.
Lemma slots_two k C : 12<=C -> C mod 4=2 ->
 let u:=S (finalCall C) in let v:=launch u in let d:=lowD k 3 in let n:=markerAt 2 v in
 slots k C=(S n,middleFee (upperP k) (outR d (scaleR d (lin3e504_hist.due k v)) (S n)),None,
   Some (save (upperP k) (Z.to_N (normalGap k u)) (outR d (lin3e504_hist.due k v) n)
     (outR d (scaleR d (lin3e504_hist.due k v)) (S n)))).
Proof.
 intros L M u v d n. unfold slots. cbv zeta. rewrite (tail_phase C L),M. fold u v d n.
 change (atR d 2 (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None)))
  with (moveR d (moveR d (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None)))).
 unfold moveR. cbn [fst snd]. exact (two_next d _ _ n _).
Qed.
Theorem root_slots_two k C :
 4<=k -> firstOver k C -> 12<=C -> C mod 4=2 ->
 lin3h99_word.botGuardW (upperP k) lin3f27_link.FE (slots k C).
Proof.
 intros K F L M. rewrite (slots_two k C L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+2=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 assert (M1:S (markerAt 2 v)=markerAt 2 (S v)).
 { unfold markerAt,v,launch. rewrite !Nat.sub_diag,!Nat.add_0_l.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 apply word_guard.
 - exact (regA_PL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - exact (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)).
 - change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)),M1.
   exact (earlier k C (S v) K F ltac:(lia) ltac:(lia)).
 - pose proof (return_price k C u K F (proj2 V)) as Rt.
   assert (N0:(0<=normalGap k u)%Z).
   { destruct Rt as ((A & _) & _). pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k))). lia. }
   rewrite Z2N.id by exact N0. exact Rt.
Qed.
End lin3i09_slots.

Module lin3f23_bottom.
Import lin3b2_rle lin3e0_fastphi lin3e20_zone lin3e35_kap lin3e105_skel lin3e111_marg lin3e707_cost lin3e714_train lin3e35_hcr lin3e42_fast lin3e123_chk
 lin3e51_wakef lin3e51_vbf lin3e17_ret lin3e77_real lin3e722_gap lin3e723_word lin3e723_intro lin3e731_render lin3e136_foldv lin3e93_sweep.
Local Opaque p4 BQ.
Lemma square_scale P :
 p4 (2*P+1)=(4*(p4 P*p4 P))%Z /\ p4 (2*P+4)=(256*(p4 P*p4 P))%Z /\ p4 (2*P+3)=(64*(p4 P*p4 P))%Z.
Proof.
 replace (2*P+4) with (S (S (S (2*P+1)))) by lia. replace (2*P+3) with (S (S (2*P+1))) by lia.
 rewrite !p4S'. replace (2*P+1) with (S (P+P)) by lia. rewrite p4S',!p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia.
 lia.
Qed.
Lemma merged_word P g q :
 let p:=2*P+3 in
 RegA P -> 128<=P -> priceB P g -> residueB P g=3 -> q<=limit (2*P+1) ->
 bchk p g=true /\ (BQ q<=Z.of_N (g-bneed p)<=64*p4 (Pnx P))%Z /\ rN (g-bneed p)=3.
Proof.
 intros p R L Pr Rs Q.
 pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 destruct (square_scale P) as (S1 & S4 & S3). rewrite S1 in C.
 pose proof (paid_space P L) as Sp.
 pose proof (pow4_L p) as E1. rewrite <-p4_eq in E1.
 replace (S p) with (2*P+4) in E1 by (unfold p;lia). rewrite S4 in E1.
 pose proof (pow4_L (p-1)) as E2. rewrite <-p4_eq in E2.
 replace (S (p-1)) with (2*P+3) in E2 by (unfold p;lia). rewrite S3 in E2.
 pose proof (bneed_Z p) as N1. pose proof (bneedV_Z p ltac:(unfold p;lia)) as N2.
 rewrite LpF_eq in N1,N2.
 unfold priceB,frozenCost in Pr. fold p in Pr.
 unfold residueB,frozenCost in Rs. fold p in Rs.
 assert (Le:(bneed p<=g)%N) by lia.
 split;[|split].
 - unfold p in *. unfold bchk. rewrite (child_length _ (proj1 (proj2 R))).
   rewrite Nat.eqb_refl,(proj2 (Nat.leb_le 1 (2*P+3)) ltac:(lia)),(proj2 (N.leb_le _ _) Le). reflexivity.
 - lia.
 - unfold rN in *.
   assert (Eq:(g-bneedV p=(g-bneed p)+2*(lin3b1_jump.LpN p-lin3b1_jump.LpN (p-1))*4)%N) by (clear - Pr Sp E1 E2 N1 N2;lia).
   rewrite Eq,N.Div0.mod_add in Rs. exact Rs.
Qed.
Lemma frozen_rear P g T :
 den (runsB P (Some g) T) 0inf=itemV (Bword P g) (den T 0inf).
Proof.
 unfold runsB. rewrite sRuns_den.
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia.
 unfold Bword,asItem. cbn. reflexivity.
Qed.
End lin3f23_bottom.

Module lin3x04_gap.
Import lin3e9_unit lin3e105_skel lin3e111_marg lin3e707_cost lin3e714_train lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_gap lin3e93_sweep.
Local Opaque p4 BQ.
Lemma gap_large2 P b q :
 RegA P -> P mod 4=0 -> 128<=P -> (0<=b<=11*4^Z.of_nat P /\ b mod 4=3)%Z -> q<=limit (2*P+1) ->
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 (BQ q<=Z.of_N G<=64*p4 (2*P+4))%Z /\ rN G=1.
Proof.
 intros R D L ((B0 & B1) & B2) Q G.
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as E. cbv zeta in O.
 pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 destruct (lin3f23_bottom.square_scale P) as (S1 & S4 & _). rewrite S1 in C. rewrite S4.
 pose proof (big_price P L) as Bp. rewrite p4_eq in *.
 set (A:=(4^Z.of_nat P)%Z) in *. set (O1:=OGc (S P) (KR P) true) in *.
 assert (J:(0<=(128*A+1)*b+O1)%Z) by (clear - A B0 B2 Bp E O O1;nia).
 unfold G. split.
 - rewrite (Z2N.id _ J). split;[(clear - B0 O C;nia)|(clear - B1 O;nia)].
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,(Z2N.id _ J). change (Z.of_N 4) with 4%Z.
   assert (A4:exists a,A=(4*a)%Z).
   { unfold A. destruct P as [|P'];[(clear - L;lia)|]. exists (4^Z.of_nat P')%Z.
     rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
   destruct A4 as [a A4].
   replace ((128*A+1)*b+O1)%Z with (1+(128*a*b+b/4+O1/4+1)*4)%Z by (clear - B2 E A4;lia).
   rewrite Z_mod_plus_full. reflexivity.
Qed.
End lin3x04_gap.

Module lin3x93_wide.
Import List lin3e20_zone lin3e38_sz lin3e724_tok lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Definition richTokenW P v := (5*p4 (Pnx P)<=4*v<=128*p4 (Pnx P) /\ v mod 4=3)%Z.
Lemma rich_richW P v : richToken P v -> richTokenW P v.
Proof. intros ((A & B) & M). pose proof (lin3f27_link.p4_nonneg (Pnx P)). split;[lia|exact M]. Qed.
End lin3x93_wide.

Module lin3f30_ten.
Import List lin3e20_zone lin3e105_skel lin3e93_sweep.
Definition looseK (k:kd) := match k with KE=>KV | _=>KE end.
Definition looseH (k:kd) h := match k with K1=>flipH h | _=>h end.
Definition looseQ (k:kd) h q := match k with K1=>if Nat.eqb h 1 then 3+q else 2+q | _=>3+q end.
Lemma loose_end k h q b : k<>KV ->
 kend (k,h,q,2) true b=Some (looseK k,looseH k h,looseQ k h q,b).
Proof. destruct k;intro J;[reflexivity|reflexivity|congruence]. Qed.
Lemma trailRuns_cat a : forall b R,trailRuns (a++b) R=trailRuns a (trailRuns b R).
Proof. induction a as [|x a IH];intros b R;[reflexivity|]. cbn [app trailRuns]. rewrite IH. reflexivity. Qed.
End lin3f30_ten.

Module lin3f55_class.
Import List lin3e723_intro lin3e42_fast lin3f27_link lin3e714_train lin3f23_bottom.
Lemma word_from_price D g : RegA D -> 128<=D -> priceB D g -> residueB D g=3 -> wordOK D g.
Proof.
 intros R L Pr Rs. unfold wordOK. cbv zeta.
 pose proof (fun q Q=>merged_word D g q R L Pr Rs Q) as H. cbv zeta in H.
 assert (Z0:0<=lin3e714_train.limit (2*D+1)) by lia.
 destruct (H 0 Z0) as (B & _ & N).
 split;[exact B|]. split;[|split;[exact (proj2 (proj1 (proj2 (H 0 Z0))))|exact N]].
 intros q Q. exact (proj1 (proj1 (proj2 (H q Q)))).
Qed.
End lin3f55_class.

Module lin3f80_f30_ten.
Import List lin3f23_read lin3b2_rle lin3e17_val lin3e20_zone lin3f10_guard lin3e714_reserve lin3e105_skel lin3e93_sweep lin3e739_pay lin3e525_tick
 lin3e718_object lin3e714_train lin3f17_item lin3f30_ten.
Local Opaque p4.
Theorem loose_link mg C k h q s g :
 rOK mg -> 128<=C -> k<>KV -> looseBand C g -> Z.to_nat (mg-536870912)+(C+38)<=q -> q+C+1<=limit C ->
 margin mg (p4 C) k h q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (mg+1) (p4 (PEof C)) (looseK k) (looseH k h) (looseQ k h (q+C+1)) (rN g) e /\
  forall T,den (trailRuns [sixGap C] (runsA C (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L J [G B] Q U H.
 destruct (lin3f17_item.paid_train mg k h ltac:(unfold rOK in R0;lia) J C q s L ltac:(lia) U H) as (a & Tr & Va).
 destruct (lin3f23_read.unit_end mg C (PEof C) k h (q+C+1) _ _ _ a g s R0 L ltac:(unfold PEof;lia) ltac:(unfold PEof;lia) U J (or_introl G) ltac:(lia) (loose_end k h (q+C+1) (rN g) J) Tr Va) as (b & O & F).
 do 2 eexists. exists b. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|]. split;[exact F|].
 intro T. rewrite (view_unit [sixGap C] C g T ltac:(lia)). reflexivity.
Qed.
End lin3f80_f30_ten.

Module lin3f80_f31_pair.
Import lin3b2_rle lin3e20_zone lin3e525_tick lin3f10_guard lin3e714_train lin3e718_object lin3f23_bottom lin3f27_link lin3f31_pair lin3e93_sweep
 lin3e714_reserve.
Local Opaque lin3e93_sweep.p4.
Theorem bottom_pair1 mg P h y g q s : h<=1 ->
 rOK mg -> rOK (mg+2) -> 128<=P -> feeOK1 P y -> wordOK P g ->
 Z.to_nat (mg-536870912)+(P+40)<=q -> q+3*P+12<=limit P ->
 margin mg (p4 P) K1 (1-h) q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (mg+2) (p4 (Pnx P)) K1 (1-h) (q+3*P+9) 3 e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros Hh R0 R2 L Fee (Chk & Wl & Wu & Wr) Q Lim H.
 assert (R1:rOK (mg+1)) by (unfold rOK in *;lia).
 destruct (bottom_unit1 mg P F1 h y q s Hh R0 L ltac:(discriminate) Fee Q ltac:(lia) H) as (e & O & M).
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L1.
 destruct (word_one (mg+1) P h (q+P+4-h) e g Hh R1 ltac:(replace (mg+1+1)%Z with (mg+2)%Z by (clear;lia);exact R2) L
   ltac:(unfold Pnx;lia) ltac:(clear - Hh Q L1 Lim;lia) ltac:(clear - Hh L Q;lia) Chk
   (conj (Wl (q+P+4-h+h+(2*P+3)) ltac:(clear - Hh Q L1 Lim;lia)) Wu) M) as (a & It & End).
 rewrite Wr in End. replace (mg+1+1)%Z with (mg+2)%Z in End by lia.
 do 2 eexists. exists a.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split.
 - replace (q+3*P+9) with (q+P+4-h+h+(2*P+3)+2) by lia. exact End.
 - intro T. rewrite (view_unit [sixGap P] P y _ ltac:(clear - L;lia)),frozen_rear. reflexivity.
Qed.
End lin3f80_f31_pair.

Module lin3v23_word.
(* The same frozen word begins at K1 or at KE, according to its prefix. *)
Import lin3e20_zone lin3e714_reserve lin3e39_sz lin3f10_guard lin3f23_read lin3e723_intro lin3e723_word lin3e707_cost lin3f27_link lin3f14_frozen
 lin3e136_foldv lin3e731_render lin3e51_wakef lin3e93_sweep lin3e714_train lin3e735_full lin3e131_tgw lin3e131_foldw lin3e105_skel lin3e735_band
 lin3v04_frozen.
Local Opaque p4.
Theorem lone_word r P h q s g : let p:=2*P+3 in h<=1 ->
 (1<=r)%Z -> 128<=P -> P mod 4=0 -> ChSz P -> 64<=q -> q+1<=limit P ->
 priceB P g -> residueB P g=3 -> margin r (p4 (Pnx P)) K1 h q 1 s ->
 exists a,vitemV s (Bword P g)=Some a /\ margin r (p4 (Pnx P)) KV (1-h) (q+h+p+3) 3 a.
Proof.
 intros p H1 R L D Word Q U B T H. destruct (long_price P q L ltac:(lia)) as ([A C] & E). destruct (long_price P (q+h) L ltac:(lia)) as ([_ A0] & E1).
 destruct (spare_cost _ L) as [[Y F] G]. destruct (full_cost _ _ L D B T) as (J & W & Z0). fold p in A,A0,C,E,E1,Y,F,G,J,W,Z0.
 assert (T0:exists a,vitemV s (Bword P g)=Some a /\ margin r (p4 (Pnx P)) KV (1-h) (q+h+p+3) (rN (g-bneed p)) a);[|rewrite Z0 in T0;exact T0].
 apply (frozen_K r (Pnx P) P h q 1 s g);try assumption;try lia;fold p;try lia;[exact (conj R (Z.le_refl r))|unfold Pnx;lia|unfold p,Pnx;lia|pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia));lia|exact (bchk_fz _ _ (child_length _ Word) ltac:(lia) J)].
Qed.
Lemma word_from_E x r P (g:N) q a : x<=1 ->
 rOK r -> 128<=P -> P mod 4=0 -> priceB P g -> ChSz P -> residueB P g=3 ->
 Z.to_nat (r-536870912)+(Pnx P+36)<=q -> q+2*P+8<=limit P ->
 margin r (p4 (Pnx P)) KE x q 1 a ->
 exists y,vitemV a (Bword P g)=Some y /\ margin r (p4 (Pnx P)) K1 (1-x) (q+2*P+5+x) 3 y.
Proof.
 intros X0 R1 L D4 Pb Ch Rb Q Lim H2. destruct (full_cost P g L D4 Pb Rb) as (J & W & Z0). set (p:=2*P+3) in *. unfold Pnx in Q.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2. pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as L3.
 assert (Mono2:(p4 (2*P+4)<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 destruct (upper_room P q L ltac:(lia)) as (Rm & Sc & _). fold p in Rm,Sc.
 pose proof (small_cost p (q+x+p) ltac:(unfold p;lia) ltac:(pose proof (limit_mono P p ltac:(unfold p;lia)) as L4;unfold p,limit in *;rewrite !Nat.pow_2_r in *;(clear - L X0 L4 Lim;nia))) as S1.
 replace (q+2*P+5+x) with (q+x+p+2) by (unfold p;lia). rewrite <-Z0.
 apply (frozen_E r (Pnx P) P true x q 1 a g r (p4 (Pnx P)));try assumption;fold p;[unfold Pnx;lia|unfold p,Pnx;lia|lia|unfold p;lia|lia|exact (bchk_fz _ _ (child_length _ Ch) ltac:(unfold p;lia) J)|left;auto|lia|auto].
Qed.
End lin3v23_word.

Module lin3xv5_poly.
(* Bound the slot at C = 1 mod 4 for prices up to six times 4^P. *)
Import List lin3e9_unit lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e42_fast lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price
 lin3e722_place lin3e723_intro lin3e105_skel lin3e724_save lin3e735_fee lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Definition widePriceV P x := (0<=x /\ x<=6*4^Z.of_nat P /\ x mod 4=3)%Z.
Lemma wide_middleV P x :
 RegA P -> (P mod 4=0)%nat -> widePriceV P x -> priceA P (middleFee P x).
Proof.
 intros R D [B [U M]].
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as T.
 unfold priceA,middleFee.
 assert (C:16384*(4^Z.of_nat P*4^Z.of_nat P)<=p4 (Pnx P)).
 { rewrite p4_eq. unfold Pnx. replace (Z.of_nat (4*P+8)) with (Z.of_nat P+Z.of_nat P+(2*Z.of_nat P+8)) by lia.
   rewrite !Z.pow_add_r by (clear;lia). change (4^8) with 65536.
   pose proof (Z.pow_pos_nonneg 4 (2*Z.of_nat P) ltac:(lia) ltac:(lia)). nia. }
 set (A:=4^Z.of_nat P) in *.
 assert (J:A<=(128*A+1)*x+OGc (S P) (KR P) true<=p4 (Pnx P)) by nia.
 split.
 - rewrite Z2N.id by lia. rewrite p4_eq. exact J.
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   change (Z.of_N 4) with 4. replace ((128*A+1)*x) with (128*(A*x)+x) by ring. lia.
Qed.
Theorem wide_savedV P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> widePriceV P b ->
 lin3x93_wide.richTokenW P z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof.
 intros R D A (B & H & _) Z0. pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as F.
 exact (save_wide P a b z R D A ltac:(clear - B H F;lia) Z0).
Qed.
End lin3xv5_poly.
