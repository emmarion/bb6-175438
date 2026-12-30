(* 3 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e110_to_e766_turn e122_to_i44_rear e221_to_e308_gate e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf
 e27_to_e38_up e311_to_e525_entry e318_to_i23_rows e38_to_e239_charge e39_to_w48_pow e407_to_e490_ten e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e494_to_h10_route e495_to_e498_short
 e556_to_i44_tape e573_to_e601_four e595_to_e595_mass e623_to_w03_size e687_to_i18_cap e724_to_xv5_poly e726_to_xu2_inst e764_to_ya6_gone e768_to_ya5_kstop e772_bounds_to_bounds e774_to_xu9_res e9_to_e16_pi
 ex1_to_ya1_cond ex6u_to_xz5_up exv_to_exv_dates exv_to_zg_exit f57_to_xw7_clock f80_to_xv9_deep h17_to_x17_mark h90_to_h90_root h95_to_xx3_read v06_to_x47_face
 v20_to_ya5_stops x32_to_yb1_grow5 xb1_to_xy3_scan xe2_to_xy4_adic xv5_to_yb1_mroot xy2_to_xz1_pass xy4_to_xz6_num.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.

Module lin3yb1_stepM.
(* The root and the rows above it share a single growth bound.
   Every incoming front is accepted by the contact at the top. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3ya7_exit lin3ya7_step.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation price := lin3zh0_arrive.parentP.
Local Notation m C := (lin3e668_law.finalCall C).
(* After the charge for the rows above the root, two passes remain
   available even after the extra pass allowed by rootSlack. *)
Definition lineRoom n d CR L qe :=
 let T:=price (level n) d in let P:=upn n in
 forall g,g+2*(P+3)+10*(T+4)<=L*(P+4) -> winOK n d CR (S L) qe g.
Theorem sweep_stack n C d CR h Br f L fr qe B B1 g b out X c :
 let P:=upn n in let T:=price (level n) d in
 5<=level n -> 2*(8*level n+64)<=CR -> CR<=L -> 4*S (m C)+8<=CR ->
 rootLawOn n C CR h Br (f,3) B B1 -> lineExit n L fr qe -> fr<>FV ->
 lin3xv4_link.stackRead (Pnx P) true b (S d) g f out B1 ->
 g+10*(T+4)<=S (m C)*(Pnx P+4) -> lineRoom n d CR L qe ->
 lin3e786_clock.arrivedO true n C (B X) c ->
 exists dst q',c -[tm]->+ dst /\ q'+2*(P+3)+10*(T+4)<=qe+L*(P+4) /\
   qe+(S L-CR)*(P+3)<=q'+1 /\ 2*T<=q'<=16*T /\
   lin3i44_tape.atGM (lin3e395_band.initial_width (S n)) (S n) (10+Z.of_nat (S d)) T (out,3) q' X dst.
Proof.
 intros P T K Big Late Cost (RR & Hh & Tags & Way & Foot) (Last & Ex) Nf Lk Price Room CE.
 pose proof (lin3v06_grow.charged (d0 n) (r0 n) CR (S L) L _ ltac:(lia) Cost) as Pay.
 change (dP (d0 n)) with P in Pay. set (gr:=rowGrow (d0 n) (r0 n) CR (S L)+rootSlack n).
 assert (Cap:g+gr+2*(P+3)+10*(T+4)<=L*(P+4)) by (unfold gr,rootSlack;fold P;clear - Price Pay;lia).
 destruct (Room _ Cap) as (Low & Floor & High & Lim). fold T P in Low,Floor,High,Lim.
 pose proof (lin3i49_form.lift_le (S d) (Pnx P)) as Lift. unfold P in Lift.
 rewrite lin3i48_shape.lift_price in Lift. fold T P in Lift.
 assert (Lo:Pnx P+39<=qe) by lia. assert (Hi:qe+gr+3<=limit P) by lia.
 destruct (guard_any n CR h L K RR Tags Late Last Big) as (Ok & Gd & Pf).
 assert (Sg:savedAt n CR h (S L)+1<=gr).
 { unfold savedAt,gr,lin3f27_link.rowGrow. replace (S L-CR) with (S (L-CR)) by (clear - Late;lia). cbn [lin3e716_iter.savedCount].
   change (dP (d0 n)) with (upn n). generalize (S (L-CR)*(upn n+3)). intro. clear. lia. }
 destruct (Way X c CE) as (c1 & Run0 & Ref).
 destruct (Ex CR h _ RR Big Pf ltac:(revert Lo;unfold P,upperP,Pnx;clear;intros;lia) ltac:(fold P;lia) c1 Ref) as (mid & Run1 & At).
 unfold rearAt in At. pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as LM.
 destruct (lin3xv4_link.sweep qe ((S L-CR)*(P+3)) gr X Lk At
   ltac:(unfold P;rewrite lin3i48_shape.lift_price;fold T;clear - Low;lia) ltac:(lia)
   (fun s=>Foot (S L) fr qe s ltac:(lia) Nf Ok Gd Lo Hi)) as (dst & q' & Run & H & Lw & End).
 unfold P in End. rewrite lin3i48_shape.lift_price in End.
 exists dst,q'. split;[exact (evstep_progress_trans _ _ _ _ Run0 (progress_evstep_trans _ _ _ _ Run1 Run))|].
 split;[clear - Cap H;lia|]. split;[exact Lw|]. split;[clear - Lw Floor H High;lia|exact End].
Qed.

(* The first line uses this same crossing with d = 0. *)
Theorem step_ofE n C d CR h Br f L fr qe b Tail src :
 let k:=level n in k=d+5 -> Nat.even n=false ->
 lin3h68_root.firstOverL true k C -> 2*(8*k+64)<=CR -> CR<=L -> 4*S (m C)+8<=CR ->
 (forall B B1,lin3yb1_edge5.rowMaps n (m C) b B B1 -> rootLawOn n C CR h Br (f,3) B B1) ->
 (b=true -> f=lin3f27_link.FE) -> lineExit n L fr qe -> fr<>FV ->
 (b=true -> lin3f27_link.feeBound (lin3e588_cost.rD k 0) (lin3e588_cost.lineR k 0) (S (m C))) ->
 lineRoom n d CR L qe -> lin3x06_line.atTen n Tail src ->
 (forall p,Tail p -> lin3f49_tail.tailWidth k d p) ->
 exists dst,src -[tm]->+ dst /\ lin3v11_rear.rear (S n) d dst.
Proof.
 intros k K Odd Over Big Late Cost Root Fr Ex Nf Ask Room Ten Width.
 destruct (lin3xz1_pass.through_root true n d C true b K Over Ask) as (B & gr & Orb & Maps & Price & Back).
 destruct (Back f ltac:(intro E;rewrite (Fr E);discriminate)) as (out & Lk).
 unfold lin3x06_line.atTen in Ten. replace (level n-5) with d in Ten by (fold k;lia).
 destruct Ten as (c & R & w & Run & Rows & Hold & s & p & Ns & Sf & W).
 destruct (Orb R w c Rows) as (root & Rise & CE).
 destruct (sweep_stack n C d CR h Br f L fr qe _ _ gr b out _ _ ltac:(fold k;lia)
   Big Late Cost (Root _ _ Maps) Ex Nf Lk Price Room CE) as (mid & q' & Return & _ & _ & Win & End).
 assert (He:Nat.even (S n)=true) by (rewrite Nat.even_succ,<-Nat.negb_even,Odd;reflexivity).
 destruct (lin3v11_rear.finish n d w s p R _ q' out mid K Hold Sf Ns (Width _ W) Win
   (lin3i18_cap.width_cap_level (S n) d He) End) as (dst & Done & Rear).
 exists dst. split;[|exact Rear]. exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run Rise)
   (progress_evstep_trans _ _ _ _ Return Done)).
Qed.
Definition toRear N :=
 forall src, lin3x32_frame.lineEntry (N-1) (N-4) src ->
 exists dst,src -[tm]->+ dst /\ lin3v11_rear.rear (S N) (N-1) dst.
End lin3yb1_stepM.

Module lin3yb1_lineT.
(* A classified stack and either kind of exit lead to a measured rear. *)
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3e35_kap.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation stepFrom := lin3yb1_stepM.toRear.
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Opaque lastTurnL.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation edge3 := lin3yb1_edge5.edge3.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootX := lin3yb1_root.rootX.
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
(* Only a third-turn return can ask for one more charge. *)
Lemma extra : edge3 k -> lin3f27_link.feeBound (lin3e588_cost.rD k 0) (lin3e588_cost.lineR k 0) (S (rootM k)).
Proof.
 set (m:=rootM k) in *. pose proof (lin3yb1_own.own_eq N K9) as Ec. fold m in Ec.
 intros (T3 & _ & L3).
 assert (X15:(rootX k<=15*X k)%Z) by
   (pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia));
    unfold lin3e772_index.chargeAt in L3;lia).
 pose proof (lin3w11_rows.row_account k _ 0 (lin3e588_cost.rD k 0) _ _ eq_refl eq_refl
   (lin3e648_mark.inward true k 0 ltac:(lia))) as A.
 refine (lin3exv_edge.extra_case k 0 (rootX k) (lin3e588_cost.rD k 0) (lin3e588_cost.lineR k 0)
   (S m) ltac:(lia) eq_refl _ X15).
 unfold rootX. replace (lin3yb1_own.rootC k) with (4*S m+11) by lia.
 exact (proj1 (lin3exv_edge.root_link true k (S m) _ ltac:(lia) (A (S m) 0 (Nat.le_0_l _)))).
Qed.
(* Any exit, any root. *)
Theorem line_ends : stepFrom N.
Proof.
 set (z:=N-4).
 assert (EN:N=S (S (S (S z)))) by (unfold z,level in *;lia).
 assert (Kz:k=S z+7) by (unfold level;lia).
 destruct (lin3ya5_stops.line_stop N K9 K41) as (QE & fr & qe & Hq & Nf & Entry & Ex).
 pose proof (lin3yb1_root.start_range k) as Sr. pose proof (lin3yb1_own.own_early N K9) as Er. pose proof (lin3yb1_own.own_big N K9) as Bg.
 assert (Lt:rootS k<=QE) by lia. assert (Bs:2*(8*k+64)<=rootS k) by lia.
 destruct (lin3yb1_grow5.root_budget N (rootS k) QE K9 Sr Hq) as (Cost & Cap).
 destruct (lin3yb1_mroot.root_any N K9) as (again & Ask & h & Br & f & Fr & Law).
 intros dst0 En.
 replace (N-4) with z in En by lia. replace (N-1) with (S (S (S z))) in En |- * by lia.
 pose proof (lin3v19_floor.res_band (S (S (S z)))) as Band. rewrite <-EN in Band.
 assert (Odd:Nat.even N=false).
 { apply Bool.not_true_is_false. rewrite Nat.even_spec. intros [u E].
   pose proof (Nat.div_mod_eq (level N) 4). unfold level in *. lia. }
 pose proof (lin3x06_line.line_open_ten26 N _ dst0 _ _ Odd ltac:(right;lia) Band
   (fun v=>lin3v17_lopen.hand_bounds N (S z) v Kz) ltac:(rewrite EN;exact En)) as Ten.
 refine (lin3yb1_stepM.step_ofE N (rootC k) (S (S (S z))) (rootS k) h Br f QE fr qe again _ _
   ltac:(lia) Odd (lin3h68_root.root_dateL true k ltac:(lia)) Bs Lt Cost Law Fr Ex Nf
   (fun Hb=>extra (Ask Hb)) _ Ten (fun p H=>H)).
 intros g G. replace (k-6) with (S (S z)) in Cap by lia.
 change (lin3zh0_arrive.parentP k (S (S (S z)))) with (topT N (S z)) in G.
 apply (lin3yb1_own.own_window N K9 _ Kz _ (S QE) qe g Sr ltac:(lia) Entry).
 clear - Cap G. lia.
Qed.
End Level.

End lin3yb1_lineT.

Module lin3yb7_step.
Import Individual62 lin3r_rules lin3e221_loop.
Theorem to_rear N : 9<=level N -> level N mod 4=1 -> lin3yb1_stepM.toRear N.
Proof.
 intros K M. exact (lin3yb1_lineT.line_ends N K M).
Qed.

(* The older line statement follows by composing with any preceding run. *)
Theorem line_step k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k.
Proof.
 intros K M. assert (E:level (k-4)=k) by (unfold level;lia).
 pose proof (to_rear (k-4) ltac:(rewrite E;exact K) ltac:(rewrite E;exact M)) as H.
 unfold lin3yb1_stepM.toRear in H. unfold lin3ex1_levels.stepAt. rewrite M. intros c d Start Run En.
 replace (k-4-1) with (k-5) in H by lia. replace (k-4-4) with (k-8) in H by lia.
 destruct (H d En) as (mid & R1 & At).
 destruct (lin3v11_rear.enter _ _ _ At) as (dst & R2 & Ent).
 pose proof (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ R1 R2)) as R.
 exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|].
 unfold lin3ex1_levels.entry. replace (S k-4) with (S (k-4)) by lia.
 replace (S k-6) with (k-5) by lia. exact Ent.
Qed.
End lin3yb7_step.
