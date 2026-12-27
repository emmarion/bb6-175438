(* 20 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c3_to_d28_climb c6_to_m1_ucert e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train
 e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e17_to_f74_low e202_to_i05_turn e22_to_e55_even e232_to_e493_land e239_to_e506_start
 e26_to_e485_digits e27_to_e28_merge e331_pack_to_pack e39_to_e365_tight e39_to_w08_pow e48_to_e88_norm e51_to_e111_item e51_to_e93_frz e52_to_e53_q3
 e713_to_e722_cap e74_to_e196_spill e74_to_e84_seq e77_to_perf_ta e83_to_e89_tokj e84_to_e714_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e714_train.
Import List lin3e105_skel lin3e111_int lin3e123_tg lin3e0_fastphi lin3e35_hcr lin3e707_cost lin3e17_val lin3e707_train lin3e714_reserve lin3e714_step
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ranged P g := (p4 P<=Z.of_N g<=64*p4 P)%Z.
Definition limit P := (4*P+16)^2.
Lemma big_price P : 128<=P -> (64<=p4 P)%Z.
Proof.
 intro L. rewrite p4_eq. change 64%Z with (4^3)%Z. apply Z.pow_le_mono_r;lia.
Qed.
Lemma scale_marker r P j h q b s g :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P -> j<>KV ->
 margin r (p4 P) j h q b s -> ranged P g ->
 exists d,vmk s g=Some d /\ margin r (p4 P) j h (S q) (rN g) d.
Proof.
 intros R L (Q & C) J H (A & B). pose proof (big_price _ L).
 pose proof (small_cost P q L C).
 apply bank_marker with (b:=b);try assumption.
 unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];lia.
Qed.
Lemma scale_six r P j h p :
 (1<=r)%Z -> 128<=P -> j<>KV -> p<=P ->
 forall q s,64<=q -> q+p<=limit P -> margin r (p4 P) j h q 2 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) j h (q+p) 2 d.
Proof.
 intros R L J. induction p as [|p IH];intros A q s Q C H.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (six_bound p P ltac:(lia)) as (Y & U).
   assert (G:(mkGc j 2 q<=Z.of_N (6*LpF p))%Z).
   { destruct j;[exact (N2Z.is_nonneg _)|exact Y|contradiction]. }
   destruct (bank_marker _ _ _ _ q _ _ _ R (small_cost P q L ltac:(unfold limit in C;lia))
     (big_price _ L) Q J H G U) as (u & E & V).
   rewrite six_res in V. cbn [dtsN vtrain]. rewrite E.
   replace (q+S p) with (S q+p) by lia.
   exact (IH ltac:(lia) (S q) _ ltac:(lia) ltac:(lia) V).
Qed.
End lin3e714_train.

Module lin3e727_six.
Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e111_int lin3e525_tick lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step
 lin3e714_train lin3e93_sweep.
Definition initialK (f:bool) := if f then K1 else KE.
Definition initialH (f:bool) := if f then 0 else 1.
Lemma activeK f : initialK f<>KV.
Proof. destruct f;discriminate. Qed.
Definition funding r f P q b := margin r (p4 P) (initialK f) (initialH f) q b.
Lemma start_six r f P q s :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P -> funding r f P q 3 s ->
 exists a,vmk s (sixGap P)=Some a /\ funding r f P (S q) 2 a.
Proof.
 intros R0 L Q F.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price P L). lia. }
 destruct (scale_marker r P (initialK f) (initialH f) q 3 s _ ltac:(lia) L Q (activeK f) F G)
   as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. exists a. exact (conj E V).
Qed.
Lemma run_sixes r f P p js :
 (1<=r)%Z -> 128<=P -> Forall (fun i=>p+i<=P) js ->
 forall q s,64<=q -> q+length js<=limit P -> funding r f P q 2 s ->
 exists d,vtrain s (List.map (fun i=>(6*LpF (p+i))%N) js)=Some d /\
 funding r f P (q+length js) 2 d.
Proof.
 intros R0 L A. induction A as [|i js I F IH];intros q s Q C H;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s. auto.
 - destruct (six_bound _ _ I) as (Y & U).
   destruct (bank_marker r (p4 P) (initialK f) (initialH f) q 2 s (6*LpF (p+i))%N ltac:(lia)
     (small_cost P q L ltac:(unfold limit in C;lia)) (big_price _ L) Q (activeK f) H
     ltac:(destruct f;[exact Y|exact (N2Z.is_nonneg _)]) U) as (a & E & B).
   rewrite six_res in B. cbn [List.map vtrain]. rewrite E.
   replace (q+S (length js)) with (S q+length js) by lia.
   exact (IH (S q) _ ltac:(lia) ltac:(lia) B).
Qed.
Lemma whole_train r f P q s :
 (1<=r)%Z -> 128<=P -> 64<=q -> q+P+1<=limit P -> funding r f P q 3 s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ funding r f P (q+P+1) 2 d.
Proof.
 intros R0 L Q U H. destruct (start_six r f P q s R0 L ltac:(lia) H) as (a & E & D).
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 exact (scale_six r P (initialK f) (initialH f) P ltac:(lia) L (activeK f)
    (le_n _) (S q) a ltac:(lia) ltac:(lia) D).
Qed.
End lin3e727_six.

Module lin3e740_train.
Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e707_train lin3e707_cost lin3e714_step
 lin3e714_train lin3e727_six lin3e93_sweep.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Definition trainRoom P q p :=
 128<=p /\ p+2<=P /\ 64<=q /\ q+p+5<=limit p.
Definition endSize q p := q+p+5.
Lemma tail_train r P q p b s :
 (1<=r)%Z -> trainRoom P q p -> funding r false P q b s ->
 exists a,vtrain s (dtsN (S (S p)))=Some a /\ funding r false P (q+p+2) 2 a.
Proof.
 intros Pos (L & D & Q & U) H.
 assert (Y:q+p+5<=limit P).
 { unfold limit in *. rewrite Nat.pow_2_r in U|-*. nia. }
 assert (R:(BQ q<=Z.of_N (6*LpF (S p)))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (S p)) as E. rewrite <-p4_eq,!p4S' in E.
   pose proof (small_cost p q L ltac:(unfold limit in U;lia)). pose proof (big_price p L). lia. }
 destruct (bank_marker r (p4 P) KE 1 q b s (6*LpF (S p)) Pos (small_cost P q ltac:(lia) ltac:(unfold limit in Y;lia))
   (big_price P ltac:(lia)) Q ltac:(discriminate) H
   ltac:(unfold mkGc;destruct b as [|[|[|[|[|b]]]]];pose proof (N2Z.is_nonneg (6*LpF (S p)));lia)
   (proj2 (six_bound (S p) P ltac:(lia)))) as (a & E & F).
 rewrite six_res in F. change (dtsN (S (S p))) with ((6*LpF (S p))%N::dtsN (S p)).
 cbn [vtrain]. rewrite E. replace (q+p+2) with (S q+S p) by lia.
 exact (scale_six r P KE 1 (S p) Pos ltac:(lia) ltac:(discriminate) ltac:(lia) (S q) a ltac:(lia) ltac:(lia) F).
Qed.
End lin3e740_train.

Module lin3e740_end.
Import lin3e105_skel lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e727_six lin3e233_pass lin3e740_train lin3e93_sweep.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Definition finishPay P := Z.to_nat (p4 P).
Theorem tail_end r P q p b s :
 (1<=r)%Z -> trainRoom P q p -> funding r false P q b s ->
 exists a,vobj s (lastObj p (finishPay P))=Some a /\
 margin r (p4 P) KV 1 (endSize q p) (rN (N.of_nat (finishPay P))) a.
Proof.
 intros Pos Room H. destruct (tail_train r P q p b s Pos Room H) as (u & T & F).
 destruct Room as (L & D & Q & U).
 assert (Y:q+p+5<=limit P).
 { unfold limit in *. rewrite Nat.pow_2_r in U|-*. nia. }
 pose proof (big_price P ltac:(lia)) as B.
 assert (E:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 pose proof (small_cost P (q+p+2) ltac:(lia) ltac:(unfold limit in Y;lia)) as C.
 destruct (bank_end r (p4 P) KE 1 (q+p+2) u (N.of_nat (finishPay P)) KV 1 (3+(q+p+2))
   Pos C B ltac:(lia) ltac:(discriminate) F ltac:(lia) ltac:(lia) eq_refl)
    as (d & O & G).
 exists d. unfold endSize. replace (q+p+5) with (3+(q+p+2)) by lia.
 split;[cbn [lastObj vobj];rewrite T;exact O|exact G].
Qed.
End lin3e740_end.

Module lin3f43_vend.
Import List lin3e714_reserve lin3e126_foldz lin3e111_marg lin3e82_word lin3e105_skel lin3f10_guard lin3e93_sweep.
Local Opaque p4 lin3e107_sweep.vfrzX vmk vend.
Lemma mde_bound q : (4*(mdeZ (Z.of_nat q)+1)+32*Z.of_nat q+76<=BQ q)%Z.
Proof.
 unfold BQ,mdeZ. cbv zeta. polys q. unfold mfZ in *. nia.
Qed.
Local Opaque BQ.
Lemma bres_end V g : (exists j,(V=4*j-Z.of_N g)%Z) -> bres V=rN g.
Proof.
 intros (j & ->). destruct (bres_spec (4*j-Z.of_N g)) as (d & D & L).
 unfold rN. pose proof (N.mod_lt g 4 ltac:(lia)). pose proof (N.div_mod g 4 ltac:(lia)). lia.
Qed.
Ltac iftrue := match goal with |- context[if ?c then _ else _] =>
  let H:=fresh in assert (H:c=true) by (rewrite ?andb_true_iff,?Z.leb_le,?Z.ltb_lt;lia);rewrite H;clear H end.
Ltac iffalse := match goal with |- context[if ?c then _ else _] =>
  let H:=fresh in assert (H:c=false) by (apply Z.leb_gt;lia);rewrite H;clear H end.
Lemma vend_e r X h q b s g :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X KE h q b s ->
 exists a h' q',vendV s g=Some a /\ margin r X KE h' q' (rN g) a /\ q+1<=q'.
Proof.
 intros R0 A Q [L U] F. pose proof R0 as [R1 _].
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 destruct F as (-> & Len & -> & _).
 pose proof (mde_bound q) as MB. assert (ME:(0<=mdeZ (Z.of_nat q))%Z) by (unfold mdeZ;nia). pose proof (bres_lt I) as BL. assert (PP:(0<p4 q)%Z) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (RN:rN g<4) by (unfold rN;pose proof (N.mod_lt g 4 ltac:(lia));lia).
 assert (NN:(0<=r*(224*X-Z.of_N g-16))%Z) by (apply Z.mul_nonneg_nonneg;lia).
 unfold keep in D. cbn [isV zl] in D.
 destruct Hd as [|hd [|i l]];cbn [Mg] in M.
 - cbn [vendV]. unfold lval. cbn [hv].
   destruct M as [M|M].
   + iftrue. iftrue. eexists. exists 1,(1+q). split;[reflexivity|]. split;[|lia].
     split.
     * cbn [fits length]. repeat split. unfold bokP. left. split;[exact RN|]. apply bres_end.
       exists (-2*I-4+4*p4 q)%Z. lia.
     * exists (8*m-Z.of_N g-16)%Z. cbn [Mg zl Z.of_nat]. change (1+q) with (S q). rewrite !p4S'.
       unfold keep. cbn [isV]. split;[split;lia|lin3xs6_rel.resc].
   + iftrue. iffalse. iftrue. eexists. exists 1,(1+q). split;[reflexivity|]. split;[|lia].
     split.
     * cbn [fits length]. repeat split. unfold bokP. left. split;[exact RN|]. apply bres_end.
       exists (-2*I-4+4*p4 q)%Z. lia.
     * exists (8*m-Z.of_N g-16)%Z. cbn [Mg zl Z.of_nat]. change (1+q) with (S q). rewrite !p4S'.
       unfold keep. cbn [isV]. split;[split;lia|lin3xs6_rel.resc].
 - destruct M as [Hh M].
   assert (Cases:hd=0 \/ hd=1) by lia. clear Hh.
   destruct Cases as [-> | ->];cbn [Z.of_nat Pos.of_succ_nat] in M;
   cbn [vendV];unfold lval;cbn [hv];rewrite p4S';cbn [Z.of_nat Pos.of_succ_nat];
   (iftrue;exists ((KE,[],2+q,(-8*I-16+32*p4 q-Z.of_N g)%Z):sst),0,(2+q);split;[reflexivity|];split;[|lia];
    split;
    [cbn [fits length];repeat split;unfold bokP;left;split;[exact RN|];apply bres_end;
     exists (-2*I-4+8*p4 q)%Z;lia
    |exists (8*m-Z.of_N g-16)%Z;cbn [Mg zl];change (2+q) with (S (S q));rewrite !p4S';
     unfold keep;cbn [isV];split;[|lin3xs6_rel.resc]]).
   + left. lia.
   + right. lia.
 - destruct M.
Qed.
End lin3f43_vend.

Module lin3h84_ice.
Import List lin3r_rules lin3r_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d27_death lin3e17_val lin3e0_fastphi lin3e35_kap
 lin3e96_ind lin3e91_chain lin3e714_reserve lin3e740_end lin3e707_train lin3e707_cost lin3e111_int lin3e714_step lin3e714_train lin3f10_guard
 lin3e52_even lin3e126_foldz lin3f43_vend lin3e93_sweep.
Local Opaque lin3e27_geo.lam2 lin3e137_cnt.cntA lin3e107_sweep.vfrzX vmk vend p4 lin3e111_marg.BQ.
Lemma vend_shape q I g a :
 vendV (KE,[],q,I) g=Some a -> exists h I',a=(KE,[h],S q,I') /\ h<=1.
Proof.
 unfold vendV. intro H.
 repeat match type of H with (if ?c then _ else _)=_ => destruct c end;try discriminate;
 injection H as <-;eexists;eexists;(split;[reflexivity|lia]).
Qed.
Lemma vtrain_ice r P q1 p a :
 rOK r -> 128<=P -> p<=P -> 64<=q1 -> q1+p+3<=limit P ->
 margin r (p4 P) KE 0 q1 4 a ->
 exists d h I b',vobjZ a (ZV (dtsN (S p)) (N.of_nat (finishPay P)))=Some d /\
 d=(KE,[h],q1+p+2,I) /\ h<=1 /\ margin r (p4 P) KE 1 (q1+p+2) b' d.
Proof.
 intros R0 L LP Q Y F. pose proof R0 as [R1 _].
 pose proof (big_price P L) as B.
 destruct (bank_marker r (p4 P) KE 0 q1 4 a (6*LpF p) R1
   (small_cost P q1 L ltac:(unfold limit in Y;lia)) B Q ltac:(discriminate)
   F (N2Z.is_nonneg _) (proj2 (six_bound p P LP))) as (d0 & E & H).
 rewrite six_res in H.
 destruct (scale_six r P KE 0 p R1 L ltac:(discriminate) LP (S q1) d0 ltac:(lia) ltac:(lia) H)
   as (u & Train & Next).
 pose proof (small_cost P (S q1+p) L ltac:(unfold limit in Y;lia)) as C.
 assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (vend_e r (p4 P) 0 (S q1+p) 2 u (N.of_nat (finishPay P)) R0 B ltac:(lia) ltac:(lia) Next)
    as (d & h' & q' & O & Good & Sz).
 destruct u as [[[ku Hu] qu] Iu]. destruct Next as [(-> & Len & -> & _) _].
 destruct Hu;[|discriminate Len].
 destruct (vend_shape _ _ _ _ O) as (h & I' & -> & Hh).
 destruct Good as [Fit Mar]. pose proof Fit as (_ & Lh & Lq & _). cbn [length] in Lh. subst h' q'.
 exists (KE,[h],S (S q1+p),I'),h,I'. eexists.
 replace (q1+p+2) with (S (S q1+p)) by lia.
 split;[|split;[reflexivity|split;[exact Hh|exact (conj Fit Mar)]]].
 cbn [vobjZ dtsN vtrain]. rewrite E,Train. exact O.
Qed.
Definition iceFar (q:nat) : side := trainR (lin3e51_wake.dts q) (lin3e50_btrain.Db *> const s0).
Lemma ice_walk X B w T :
 2<=X -> Forall (le 2) B ->
 ls (ls 0inf (B++lin3d24_leftend.KA)) [2;X] {{C}}> [S1;S0] *> [S0] *> [S0]^^w *> T -[tm]->+
 lin3d38_level0.Barr0 (lin3e23_body.retS B ([S0]^^(X-2) *> mk6 *> [S0]^^w *> T)).
Proof.
 intros HX HB.
 pose proof (lin3e52_even.walk_outX [2;X] B (repeat Tp (S w)) T
   ltac:(constructor;[lia|constructor;[lia|exact HB]]) eq_refl) as Wk.
 unfold lin3w_wipe.CHr in Wk. rewrite lin3w_episodes.rs_rep_nil in Wk.
 rewrite lin3e23_body.retS_app in Wk. cbn [lin3e23_body.retS repeat tl0] in Wk.
 rewrite lin3w_episodes.rs_rep_nil in Wk. exact Wk.
Qed.
Lemma Fin_train l : forall v, lin3e25_body.Fin v -> lin3e25_body.Fin (trainR l v).
Proof.
 induction l as [|h l IH];intros v F;[exact F|].
 cbn [trainR]. apply lin3e25_body.Fin_app. apply lin3e25_body.Fin_pow. exact (IH v F).
Qed.
Theorem ice_death n (a:N) q :
 (lin3e91_chain.thrD n<=Z.of_N a)%Z ->
 exists gd,
  (Z.of_nat gd=lin3e91_chain.gfar (S n) (lin3e96_ind.Fb0of n a)-4
     -lin3d25_comp.Uout (P0K (S (S n)+2))-lin3d27_death.Kd (P0K (S (S n)+2)))%Z /\
  lin3d38_level0.Barr0 (lin3e23_body.retS (map N.to_nat (lin3e84_seq.pinchK n))
     ([S0]^^(N.to_nat a) *> iceFar (S q))) -[tm]->+
  lin3e96_ind.DthAt (S n) (lin3e91_chain.Fb1R (S n)) false gd (iceFar (S q)).
Proof.
 intro Hreg.
 set (X:=trainR (lin3e51_wake.dts q) (lin3e50_btrain.Db *> const s0)).
 assert (HX:lin3e25_body.Fin X).
 { apply Fin_train. apply lin3e25_body.Fin_app. exact (lin3e25_body.Fin_den []). }
 assert (EX:iceFar (S q)=mk6 *> [S0]^^(6*Lp q) *> X) by reflexivity.
 rewrite EX.
 destruct (Nat.even n) eqn:En.
 - destruct (lin3e91_chain.pinch_death_e n a (6*Lp q) X Hreg HX En) as (gd & Eg & R).
   rewrite <-(lin3e96_ind.DthAt_Er (S n) _ gd _ (lin3e96_ind.evS_f n En)) in R.
   exists gd. split;[exact Eg|exact R].
 - assert (Ho:Nat.odd n=true) by (unfold Nat.odd;rewrite En;reflexivity).
   destruct (lin3e91_chain.pinch_death_o n a (6*Lp q) X Hreg HX Ho) as (gd & Eg & R).
   rewrite <-(lin3e96_ind.DthAt_Or (S n) _ gd _ (lin3e96_ind.evS_t n En)) in R.
   exists gd. split;[exact Eg|exact R].
Qed.
End lin3h84_ice.

Module lin3e722_gap.
Import lin3e9_unit lin3e20_zone lin3e27_merge lin3e42_fast lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e27_geo.lam2 p4.
Lemma paid_band A L p O b c :
 1000000<=A -> 3*L=4*A-1 -> 0<=p -> 12*p+4<=4*A ->
 128*(A*A)<=O<=1024*(A*A) ->
 0<=b -> 4*b<=A -> 0<=c -> 4*c<=A ->
 let g:=(128*A+1)*b+O in
 0<=g /\ A<=g-4+4*c-(24*L-9*p-4)-(8*L-3*p-4)<=2048*(A*A).
Proof.
 intros B E F H L0 J M N C g.
 assert (0<=A*b) by nia. assert (4*(A*b)<=A*A) by nia.
 assert (1000000*A<=A*A) by nia. unfold g. split;lia.
Qed.
Lemma og_digit P : RegA P -> (P mod 4=0)%nat ->
 OGc (S P) (KR P) true mod 4=2.
Proof.
 intros R D. rewrite <-(OGf_eq P R). unfold OGf,PEf.
 apply Nat.mod_divide in D;[|lia]. destruct D as [z ->]. lia.
Qed.
Lemma paid_space P : (128<=P)%nat ->
 2048*(p4 P*p4 P)<=p4 (Pnx P).
Proof.
 intro L. rewrite !p4_eq. change 2048 with (2*4^5).
 rewrite <-Z.mul_assoc, <-!Z.pow_add_r by lia.
 assert (A:0<=4^(5+(Z.of_nat P+Z.of_nat P))) by (apply Z.pow_nonneg;lia).
 assert (4^(5+(Z.of_nat P+Z.of_nat P)+1)<=4^Z.of_nat (Pnx P)) by
   (apply Z.pow_le_mono_r;unfold Pnx;lia).
 rewrite Z.pow_add_r in H by lia. lia.
Qed.
End lin3e722_gap.

Module lin3e723_train.
Import lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e105_skel lin3e111_int lin3e111_marg lin3e707_train lin3e707_cost lin3e714_reserve
 lin3e714_step lin3e714_train lin3e93_sweep.
Local Opaque p4 BQ.
Definition wideEnough P q :=
 128<=P /\ 64<=q /\ q+(2*P+2)<=limit (2*P+1).
Lemma wider P q :
 q<=limit P+3 -> 128<=P -> 64<=q -> wideEnough P q.
Proof.
 intros G H L. unfold wideEnough,limit in *. rewrite Nat.pow_2_r in G|-*. repeat split;nia.
Qed.
Lemma upper_cost P q :
 wideEnough P q ->
 (BQ q<=p4 (2*P+1)<=p4 (Pnx P))%Z /\
 q+(2*P+2)<=limit (Pnx P).
Proof.
 intros (L & Q & D).
 split;[split|].
 - apply small_cost;[lia|unfold limit in D;lia].
 - rewrite !p4_eq. apply Z.pow_le_mono_r;unfold Pnx;lia.
 - unfold limit,Pnx in *. rewrite Nat.pow_2_r in D|-*. nia.
Qed.
End lin3e723_train.

Module lin3e723_word.
Import lin3b1_jump lin3e0_fastphi lin3e20_zone lin3e35_kap lin3e35_hcr lin3e39_sz lin3e51_vbf lin3e51_wakef lin3e98_real lin3e111_marg lin3e123_tg
 lin3e707_train lin3e714_train lin3e93_sweep.
Local Opaque p4 BQ.
Lemma cell_shift p :
 1<=p -> kapG 1 (S p)=N.of_nat (S p) -> kapG 2 p=N.of_nat p.
Proof.
 intros L H. pose proof (LpN_lin p).
 change (kapG 1 (1+p)=N.of_nat (S p)) in H.
 rewrite kapG_split in H by lia.
 change (1+kapG 2 p=N.of_nat (S p))%N in H. lia.
Qed.
Theorem child_length P : ChSz P -> fzOK (2*P+3).
Proof.
 intro H. set (p:=2*P+3).
 assert (A:1<=p) by (unfold p;lia).
 assert (E:kapG 1 (S p)=N.of_nat (S p)).
 { replace (S p) with (2*P+4) by (unfold p;lia). exact (proj1 (proj2 (proj2 H))). }
 pose proof (cell_shift p A E) as B. pose proof (LpN_lin p) as D. rewrite LpN_eq in D.
 pose proof (fz_cells p ltac:(lia)) as V. unfold fzOK. rewrite fzcl_eq. lia.
Qed.
Lemma size_check P g :
 ChSz P -> (bneedV (2*P+3)<=g)%N -> bchkV (2*P+3) g=true.
Proof.
 intros H U. unfold bchkV. rewrite (child_length _ H).
 rewrite Nat.eqb_refl,(proj2 (Nat.leb_le 3 (2*P+3)) ltac:(lia)),(proj2 (N.leb_le _ _) U). reflexivity.
Qed.
Lemma room_frozen P :
 128<=P -> (p4 (2*P+1)<=frzroom KV (2*P+3)<=64*p4 (Pnx P))%Z.
Proof.
 intro H. unfold frzroom. cbn [isV]. replace (2*P+3-1) with (2*P+2) by lia.
 split.
 - rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (2*P+2)).
   assert (p4 (2*P+1)<=4^Z.of_nat (S (2*P+2)))%Z by (rewrite p4_eq;apply Z.pow_le_mono_r;lia).
   pose proof (big_price (2*P+1) ltac:(lia)). lia.
 - pose proof (proj2 (six_bound (2*P+2) (Pnx P) ltac:(unfold Pnx;lia))) as B.
   rewrite LpF_eq in B. exact B.
Qed.
End lin3e723_word.

Module lin3e723_intro.
Import lin3e20_zone lin3e39_sz lin3e51_vbf lin3e51_sweepv lin3e105_skel lin3e107_sweep lin3e707_cost lin3e714_reserve lin3e714_train lin3e723_word
 lin3e723_train lin3e93_sweep.
Local Opaque p4 lin3e111_marg.BQ.
Definition frozenCost P := bneedV (2*P+3).
Definition priceB P g :=
 (p4 (Pnx P)<=Z.of_N g-Z.of_N (frozenCost P)<=64*p4 (Pnx P))%Z.
Definition residueB P g := rN (g-frozenCost P)%N.
End lin3e723_intro.

Module lin3e727_middle.
Import lin3e17_val lin3e105_skel lin3e108_l1 lin3e111_int lin3e111_marg lin3e123_tg lin3e331_unit lin3e525_tick lin3e707_cost lin3e707_train
 lin3e714_step lin3e714_train lin3e727_six lin3e93_sweep.
Lemma splice_pair r f P p q s g :
 (1<=r)%Z -> 128<=P -> p<=P -> 64<=q -> q+2<=limit P -> funding r f P q 2 s ->
 (4<=Z.of_N g<=64*p4 P)%Z -> (BQ (S q)<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s [g;sixGap p]=Some d /\ funding r f P (q+2) 2 d.
Proof.
 intros R0 L J Q U F B G.
 destruct (bank_marker r (p4 P) (initialK f) (initialH f) q 2 s g ltac:(lia)
    (small_cost P q L ltac:(unfold limit in U;lia)) (big_price _ L) Q (activeK f)
    F ltac:(destruct f;[exact (proj1 B)|exact (N2Z.is_nonneg _)]) (proj2 B)) as (a & E & V).
 assert (C:(mkGc (initialK f) (rN g) (S q)<=Z.of_N (sixGap p))%Z).
 { pose proof (BQ_ge (S q)). destruct f;cbn [initialK mkGc];destruct (rN g) as [|[|[|[|[|b]]]]];lia. }
 destruct (bank_marker r (p4 P) (initialK f) (initialH f) (S q) _ a _ ltac:(lia)
    (small_cost P (S q) L ltac:(unfold limit in U;lia)) (big_price _ L) ltac:(lia)
    (activeK f) V C (proj2 (six_bound p P J))) as (d & W & H).
 unfold sixGap in H. rewrite six_res in H. exists d. cbn [vtrain]. rewrite E,W.
 replace (q+2) with (S (S q)) by lia. auto.
Qed.
Theorem short_train r f P p q s t :
 let j:=P-p-1 in
 (1<=r)%Z -> 128<=P -> 1<=p<P -> 64<=q -> q+P+2<=limit P -> funding r f P q 3 s ->
 (4<=Z.of_N (t-2)%N<=64*p4 P)%Z -> (BQ (S (S q+j))<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s ((sixGap P::leanGs p j t)++dtsN p)=Some d /\ funding r f P (q+P+2) 2 d.
Proof.
 intros j R0 L J Q U F B G.
 destruct (start_six r f P q s R0 L ltac:(lia) F) as (a & E & D).
 assert (H:Forall (fun i=>p+i<=P) (rev (seq 1 j))).
 { apply Forall_forall. intros i I. apply in_rev in I. apply in_seq in I. unfold j in *. lia. }
 assert (A:length (rev (seq 1 j))=j) by now rewrite length_rev,length_seq.
 destruct (run_sixes r f P p _ R0 L H (S q) a ltac:(lia) ltac:(unfold j in *;lia) D)
   as (b & X & Y). rewrite A in Y.
 destruct (splice_pair r f P p (S q+j) b (t-2)%N R0 L ltac:(lia) ltac:(lia)
   ltac:(unfold j in *;lia) Y B G) as (c & Z0 & R).
 destruct (scale_six r P (initialK f) (initialH f) p ltac:(lia) L (activeK f) ltac:(lia)
   (S q+j+2) c ltac:(lia) ltac:(unfold j in *;lia) R) as (d & M & N0).
 exists d. split.
 - rewrite lean_fast. unfold fast_lean. cbn [app vtrain]. rewrite E,<-app_assoc,vtrain_app,X.
   rewrite vtrain_app. unfold sixGap in Z0. rewrite Z0. exact M.
 - replace (q+P+2) with (S q+j+2+p) by (unfold j;lia). exact N0.
Qed.
End lin3e727_middle.

Module lin3e734_hold.
Import lin3e51_vbf lin3e105_skel lin3e107_skel lin3e107_sweep lin3e111_marg lin3e123_tg lin3e714_reserve lin3e93_sweep.
Local Opaque p4 BQ vfrzX vmk vend.
Lemma variable_frozen r X q p s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z -> (BQ q<=frzroom KV p<=64*X)%Z ->
 bchkV p g=true -> margin r X KV 1 q 1 s ->
 exists a,vfrzX s p g=Some a /\ margin r X KE 0 q 5 a.
Proof.
 intros Pos A Q C [L U] G F.
 destruct (bounds r _ _ _ _ _ _ ltac:(lia) A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kfrzX (KV,1,q,1)=Some (KE,0,q,5)) by reflexivity.
 destruct (vfrzX_mg KV Hd q I p g m ltac:(lia) M B L G
   (kfrzX_law _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - eapply vfrzX_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold keep,frzM in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma variable_false r X q s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z ->
 (BQ q<=Z.of_N g<=64*X)%Z -> margin r X KE 0 q 2 s ->
 exists a,vend s false g=Some a /\ margin r X K1 0 (q+2) (rN g) a.
Proof.
 intros Pos A Q C [L U] F.
 destruct (bounds r _ _ _ _ _ _ ltac:(lia) A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & R).
 assert (K:kend (KE,0,q,2) false (rN g)=Some (K1,0,2+q,rN g)) by reflexivity.
 destruct (vend_mg KE Hd q I false g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ K R)) as (a & E & H & T).
 exists a. split;[exact E|]. split.
 - replace (q+2) with (2+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact H|]. unfold keep,endM,endR in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
End lin3e734_hold.

Module lin3e734_train.
Import lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e105_skel lin3e111_int lin3e111_marg lin3e707_train lin3e714_reserve lin3e714_step
 lin3e714_train lin3e723_train lin3e93_sweep.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Lemma variable_train r P q s :
 (1<=r)%Z -> wideEnough P q -> margin r (p4 (Pnx P)) KE 0 q 5 s ->
 exists u,vtrain s (dtsN (2*P+2))=Some u /\
 margin r (p4 (Pnx P)) KE 0 (q+(2*P+2)) 2 u.
Proof.
 intros Pos D H. destruct (upper_cost _ _ D) as ([A B] & C).
 destruct D as (L & Q & _).
 set (j:=2*P+1). assert (J:j<=Pnx P) by (unfold j,Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(lia)) as Y.
 assert (G:(BQ q<=Z.of_N (6*LpF j))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price j ltac:(unfold j;lia)). fold j in A. lia. }
 destruct (bank_marker r _ KE 0 q 5 s (6*LpF j)%N ltac:(lia) (Z.le_trans _ _ _ A B)
    Y Q ltac:(discriminate) H G (proj2 (six_bound _ _ J))) as (a & E & V).
 rewrite six_res in V. replace (2*P+2) with (S j) by (unfold j;lia).
 cbn [dtsN vtrain]. rewrite E. replace (q+S j) with (S q+j) by lia.
 exact (scale_six r (Pnx P) KE 0 j ltac:(lia) ltac:(lia) ltac:(discriminate)
   J (S q) a ltac:(lia) ltac:(unfold j;lia) V).
Qed.
End lin3e734_train.

Module lin3e737_ramp.
Import lin3e105_skel lin3e123_tg lin3e714_train lin3e93_sweep.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Definition halfP P := 2*P+6.
Definition smallFee P g :=
 (p4 P<=Z.of_N g<=p4 (halfP P))%Z /\ rN g=1.
Lemma raise_bound r P M q :
 (1<=r<=Z.of_nat P)%Z -> 128<=P -> P<=M -> P+M<=q -> lin3xs6_rel.liftR r (p4 M) q.
Proof. intros D L Y Q. left. exists M. split;[reflexivity|lia]. Qed.
End lin3e737_ramp.

Module lin3e737_train.
Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e111_int lin3e111_marg lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train
 lin3e723_train lin3e93_sweep lin3e737_ramp.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Lemma half_train r P q s :
 (1<=r)%Z -> wideEnough P q -> margin r (p4 (halfP P)) KE 0 q 5 s ->
 exists u,vtrain s (dtsN (2*P+2))=Some u /\
 margin r (p4 (halfP P)) KE 0 (q+(2*P+2)) 2 u.
Proof.
 intros Pos D H. destruct (upper_cost _ _ D) as ([A _] & _).
 assert (B:(p4 (2*P+1)<=p4 (halfP P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold halfP;lia).
 destruct D as (L & Q & Upper).
 set (j:=2*P+1). assert (J:j<=halfP P) by (unfold j,halfP;lia).
 pose proof (big_price (halfP P) ltac:(lia)) as Y.
 assert (G:(BQ q<=Z.of_N (6*LpF j))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price j ltac:(unfold j;lia)). fold j in A. lia. }
 destruct (bank_marker r _ KE 0 q 5 s (6*LpF j)%N ltac:(lia) (Z.le_trans _ _ _ A B)
    Y Q ltac:(discriminate) H G (proj2 (six_bound _ _ J))) as (a & E & V).
 rewrite six_res in V. replace (2*P+2) with (S j) by (unfold j;lia).
 cbn [dtsN vtrain]. rewrite E. replace (q+S j) with (S q+j) by lia.
 exact (scale_six r (halfP P) KE 0 j ltac:(lia) ltac:(lia) ltac:(discriminate)
   J (S q) a ltac:(lia) ltac:(unfold j,halfP,limit in *;rewrite Nat.pow_2_r in Upper|-*;nia) V).
Qed.
End lin3e737_train.

Module lin3e737_frozen.
Import lin3e0_fastphi lin3e20_zone lin3e35_hcr lin3e39_sz lin3e51_vbf lin3e51_sweepv lin3e107_sweep lin3e111_marg lin3e707_train lin3e707_cost
 lin3e714_reserve lin3e714_train lin3e723_word lin3e723_train lin3e723_intro lin3e727_six lin3e734_hold lin3e93_sweep lin3e737_ramp lin3e737_train.
Local Opaque p4 BQ vfrzX vmk vend.
Lemma room_half P :
 128<=P -> (p4 (2*P+1)<=frzroom KV (2*P+3)<=64*p4 (halfP P))%Z.
Proof.
 intro H. unfold frzroom. cbn [isV]. replace (2*P+3-1) with (2*P+2) by lia.
 split.
 - rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (2*P+2)).
   assert (p4 (2*P+1)<=4^Z.of_nat (S (2*P+2)))%Z by (rewrite p4_eq;apply Z.pow_le_mono_r;lia).
   pose proof (big_price (2*P+1) ltac:(lia)). lia.
 - pose proof (proj2 (six_bound (2*P+2) (halfP P) ltac:(unfold halfP;lia))) as B.
   rewrite LpF_eq in B. exact B.
Qed.
Theorem staged_B r P q s g :
 (1<=r<=Z.of_nat P)%Z -> halfP P+P+4<=q -> ChSz P -> wideEnough P q -> priceB P g -> margin r (p4 (halfP P)) KV 1 q 1 s ->
 exists a,vobjX s (OB (2*P+3) g)=Some a /\ funding (r+1) true (Pnx P) (q+PEof P) (residueB P g) a.
Proof.
 intros Pos Q0 Word W Band H.
 assert (XY:pX s (2*P+3)=2*P+2 /\ bnX s (2*P+3)=frozenCost P).
 { destruct s as [[[j Hd] y] I]. destruct H as [(-> & _) _].
   cbn [pX bnX kOf isV]. split;[lia|reflexivity]. }
 destruct XY as [X Y].
 destruct (upper_cost _ _ W) as ([L U] & C).
 pose proof W as (M & Q & D).
 assert (A:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ A) as F.
 pose proof (room_half P M) as T.
 pose proof (big_price (halfP P) ltac:(unfold halfP;lia)) as F0.
 assert (U0:(p4 (2*P+1)<=p4 (halfP P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold halfP;lia).
 unfold priceB in Band.
 assert (Check:bchkV (2*P+3) g=true) by (apply size_check;[exact Word|unfold frozenCost in Band;lia]).
 destruct (variable_frozen r _ q (2*P+3) s g (proj1 Pos) F0 Q ltac:(lia) ltac:(lia) Check H) as (v & E & J).
 destruct (half_train r P q v (proj1 Pos) W J) as (u & R & G).
 pose proof (small_cost (2*P+1) (q+(2*P+2)) ltac:(lia) D) as B.
 pose proof (raise_bound r P (Pnx P) (q+(2*P+2)) Pos M ltac:(unfold Pnx;lia) ltac:(unfold Pnx,halfP in *;lia)) as Cost.
 pose proof (lift_reserve r (p4 (halfP P)) (p4 (Pnx P)) KE 0 (q+(2*P+2)) 2 u (proj1 Pos) ltac:(lia) ltac:(lia) Cost G) as Next.
 destruct (variable_false (r+1) _ (q+(2*P+2)) u (g-frozenCost P)%N ltac:(lia) F ltac:(lia) (Z.le_trans _ _ _ B U)
   ltac:(lia) Next) as (a & Z0 & K).
 exists a. split.
 - cbn [vobjX]. rewrite E,X,Y,R. exact Z0.
 - replace (q+PEof P) with (q+(2*P+2)+2) by (unfold PEof;lia). exact K.
Qed.
End lin3e737_frozen.

Module lin3f27_far.
Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e707_train lin3e707_cost lin3e714_reserve
 lin3e714_step lin3e714_train lin3e740_train lin3e93_sweep.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Lemma far_units r P kk hh q p b s :
 (1<=r)%Z -> trainRoom P q p -> kk<>KV -> margin r (p4 P) kk hh q b s ->
 exists a,vtrain s (dtsN (S (S p)))=Some a /\ margin r (p4 P) kk hh (q+p+2) 2 a.
Proof.
 intros Pos (L & D & Q & U) J H.
 assert (Y:q+p+5<=limit P).
 { unfold limit in *. rewrite Nat.pow_2_r in U|-*. nia. }
 assert (R:(BQ q<=Z.of_N (6*LpF (S p)))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (S p)) as E. rewrite <-p4_eq,!p4S' in E.
   pose proof (small_cost p q L ltac:(unfold limit in U;lia)). pose proof (big_price p L). lia. }
 pose proof (six_bound (S p) P ltac:(lia)) as S6.
 destruct (bank_marker r (p4 P) kk hh q b s (6*LpF (S p)) Pos (small_cost P q ltac:(clear - D L;lia) ltac:(unfold limit in Y;(clear - L Y;lia)))
   (big_price P ltac:(clear - D L;lia)) Q J H
   ltac:(unfold mkGc;destruct kk,b as [|[|[|[|[|b]]]]];pose proof (N2Z.is_nonneg (6*LpF (S p)));try (clear - H0 R S6;lia);congruence)
   (proj2 (six_bound (S p) P ltac:(clear - D;lia)))) as (a & E & F).
 rewrite six_res in F. change (dtsN (S (S p))) with ((6*LpF (S p))%N::dtsN (S p)).
 cbn [vtrain]. rewrite E. replace (q+p+2) with (S q+S p) by lia.
 exact (scale_six r P kk hh (S p) Pos ltac:(lia) J ltac:(lia) (S q) a ltac:(lia) ltac:(lia) F).
Qed.
End lin3f27_far.

Module lin3f75_vend.
Import List lin3e714_reserve lin3e126_foldz lin3e111_marg lin3e82_word lin3e105_skel lin3f10_guard lin3e93_sweep lin3f43_vend.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Lemma vend_e2 r X h q b s g :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X KE h q b s ->
 exists a h' q',vendV s g=Some a /\ margin r X KE h' q' (rN g) a /\ q+1<=q'<=q+2.
Proof.
 intros R0 A Q [L U] F. pose proof R0 as [R1 _].
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 destruct F as (-> & Len & -> & _).
 pose proof (mde_bound q) as MB. assert (ME:(0<=mdeZ (Z.of_nat q))%Z) by (unfold mdeZ;nia). pose proof (bres_lt I) as BL. assert (PP:(0<p4 q)%Z) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (RN:rN g<4) by (unfold rN;pose proof (N.mod_lt g 4 ltac:(lia));lia).
 assert (NN:(0<=r*(224*X-Z.of_N g-16))%Z) by (apply Z.mul_nonneg_nonneg;lia).
 unfold keep in D. cbn [isV zl] in D.
 destruct Hd as [|hd [|i l]];cbn [Mg] in M.
 - cbn [vendV]. unfold lval. cbn [hv].
   destruct M as [M|M].
   + iftrue. iftrue. eexists. exists 1,(1+q). split;[reflexivity|]. split;[|lia].
     split.
     * cbn [fits length]. repeat split. unfold bokP. left. split;[exact RN|]. apply bres_end.
       exists (-2*I-4+4*p4 q)%Z. lia.
     * exists (8*m-Z.of_N g-16)%Z. cbn [Mg zl Z.of_nat]. change (1+q) with (S q). rewrite !p4S'.
       unfold keep. cbn [isV]. split;[split;lia|lin3xs6_rel.resc].
   + iftrue. iffalse. iftrue. eexists. exists 1,(1+q). split;[reflexivity|]. split;[|lia].
     split.
     * cbn [fits length]. repeat split. unfold bokP. left. split;[exact RN|]. apply bres_end.
       exists (-2*I-4+4*p4 q)%Z. lia.
     * exists (8*m-Z.of_N g-16)%Z. cbn [Mg zl Z.of_nat]. change (1+q) with (S q). rewrite !p4S'.
       unfold keep. cbn [isV]. split;[split;lia|lin3xs6_rel.resc].
 - destruct M as [Hh M].
   assert (Cases:hd=0 \/ hd=1) by lia. clear Hh.
   destruct Cases as [-> | ->];cbn [Z.of_nat Pos.of_succ_nat] in M;
   cbn [vendV];unfold lval;cbn [hv];rewrite p4S';cbn [Z.of_nat Pos.of_succ_nat];
   (iftrue;exists ((KE,[],2+q,(-8*I-16+32*p4 q-Z.of_N g)%Z):sst),0,(2+q);split;[reflexivity|];split;[|lia];
    split;
    [cbn [fits length];repeat split;unfold bokP;left;split;[exact RN|];apply bres_end;
     exists (-2*I-4+8*p4 q)%Z;lia
    |exists (8*m-Z.of_N g-16)%Z;cbn [Mg zl];change (2+q) with (S (S q));rewrite !p4S';
     unfold keep;cbn [isV];split;[|lin3xs6_rel.resc]]).
   + left. lia.
   + right. lia.
 - destruct M.
Qed.
End lin3f75_vend.

Module lin3f71_body.
Import lin3e20_zone lin3e714_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e83_law.pK.
Lemma body_rooms P t h m2 :
 let P2:=Pnx P in let lo:=4*P+45 in let hi:=lin3e714_train.limit P+P+2+m2 in
 5<=t -> t<=P -> h<=P -> m2<=P ->
 64<=lo /\ Pnx P2+36<=lo+t*(P2+3) /\ hi+t*(P2+3)+h+3*P2+14<=lin3e714_train.limit P2.
Proof.
 intros P2 lo hi T0 T H M. unfold lo,hi,P2,lin3e714_train.limit,Pnx. rewrite !Nat.pow_2_r.
 pose proof (Nat.mul_le_mono_r t P (4*P+8+3) T) as U.
 pose proof (Nat.mul_le_mono_r 4 t (4*P+8+3) ltac:(lia)) as L.
 split;[lia|]. split;[lia|]. nia.
Qed.
End lin3f71_body.

Module lin3x04_gap.
Import lin3e9_unit lin3e105_skel lin3e111_marg lin3e707_cost lin3e714_train lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_gap lin3e93_sweep.
Local Opaque lin3e27_geo.lam2 p4 BQ.
Lemma square_scale P :
 p4 (2*P+1)=(4*(p4 P*p4 P))%Z /\ p4 (2*P+4)=(256*(p4 P*p4 P))%Z /\ p4 (2*P+3)=(64*(p4 P*p4 P))%Z.
Proof.
 replace (2*P+4) with (S (S (S (2*P+1)))) by lia. replace (2*P+3) with (S (S (2*P+1))) by lia.
 rewrite !p4S'. replace (2*P+1) with (S (P+P)) by lia. rewrite p4S',!p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia.
 lia.
Qed.
Lemma gap_large2 P b q :
 RegA P -> P mod 4=0 -> 128<=P -> (0<=b<=11*4^Z.of_nat P /\ b mod 4=3)%Z -> q<=limit (2*P+1) ->
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 (BQ q<=Z.of_N G<=64*p4 (2*P+4))%Z /\ rN G=1.
Proof.
 intros R D L ((B0 & B1) & B2) Q G.
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as E. cbv zeta in O.
 pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 destruct (square_scale P) as (S1 & S4 & _). rewrite S1 in C. rewrite S4.
 pose proof (big_price P L) as Bp. rewrite p4_eq in *.
 set (A:=(4^Z.of_nat P)%Z) in *. set (O1:=OGc (S P) (KR P) true) in *.
 assert (J:(0<=(128*A+1)*b+O1)%Z) by (clear - A B0 B2 Bp E O O1;nia).
 unfold G. split.
 - rewrite (Z2N.id _ J). split;[(clear - A B0 B2 Bp C E O O1;nia)|(clear - A B0 B1 B2 Bp E G J L O O1;nia)].
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,(Z2N.id _ J). change (Z.of_N 4) with 4%Z.
   assert (A4:exists a,A=(4*a)%Z).
   { unfold A. destruct P as [|P'];[(clear - L;lia)|]. exists (4^Z.of_nat P')%Z.
     rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
   destruct A4 as [a A4].
   pose proof (Z.div_mod b 4 ltac:(lia)) as Db. pose proof (Z.div_mod O1 4 ltac:(lia)) as Do.
   replace ((128*A+1)*b+O1)%Z with (1+(128*a*b+b/4+O1/4+1)*4)%Z by lia.
   rewrite Z_mod_plus_full. reflexivity.
Qed.
End lin3x04_gap.
