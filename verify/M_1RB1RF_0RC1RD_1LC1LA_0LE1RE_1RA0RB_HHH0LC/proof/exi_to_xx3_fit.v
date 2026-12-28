(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e107_to_e472_return e108_to_xv8_fall e111_conv_to_int
 e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e15_to_e17_bval e17_to_e54_endl e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf
 e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e478_to_e478_gen e556_to_i44_tape e724_to_xv5_poly e726_to_xu2_inst e741_to_v07_marg
 e774_to_xu9_res e77_to_e98_inst e84_to_e734_frozen e93_to_e191_boundary exi_to_xt2_walk f10_to_f10_stage f80_to_xv9_deep v07_to_xw2_touch w58_to_xw2_room.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation Lp := lin3k_phi.Lp.

Module lin3xe3_bottom.
(* mark_any : one marker read on KE by a register with the reserve X (margin r X), size one more.
   six_at, six_as : the gap 6 Lp j as a number and as sixGap j. *)
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e525_tick lin3e714_reserve lin3e714_step lin3e93_sweep.
Local Notation LpN := lin3b1_jump.LpN.
Local Opaque BQ.
Lemma mark_any r X h q b s g :
 (1<=r)%Z -> margin r X KE h q b s -> (BQ q<=X)%Z -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N g)%Z -> (Z.of_N g<=64*X)%Z -> exists d,vmk s g=Some d /\ margin r X KE h (S q) (rN g) d.
Proof.
 intros R M A B Q L U. refine (bank_marker r X KE h q b s g R A B Q ltac:(discriminate) M _ U).
 unfold mkGc. destruct b as [|[|[|[|[|b]]]]];lia.
Qed.
Lemma six_at j : Z.of_N (N.of_nat (6*Lp j))=(6*Z.of_N (LpN j))%Z.
Proof. rewrite lin3b1_jump.LpN_eq. lia. Qed.
Lemma six_as j : N.of_nat (6*Lp j)=sixGap j.
Proof. apply N2Z.inj. rewrite six_at,lin3xe3_num.six_val. reflexivity. Qed.
End lin3xe3_bottom.

Module lin3exi_bottom.
(* the fold reading of the lean rear off the line, contact 8.67 X <= x <= 10.66 X (X = 4^P), any drop scale K >= P-5.
   Date 3 mod 4 (fee and word behind train P): front FE -> F1, size + 4P+10.
   Date 1 mod 4 (fee, no word): front FE -> FV, size + 2P+7. *)
Import lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e227_upper lin3e525_tick lin3e714_reserve lin3e714_step
 lin3e714_train lin3e93_sweep lin3f10_guard lin3f23_read.
Local Opaque p4 BQ.
Lemma pow_low P j : P<=j+6 -> 10<=P -> (4096*p4 (P-10)<=4*p4 j*4)%Z.
Proof.
 intros H T. rewrite !p4_eq. replace (4096*4^Z.of_nat (P-10))%Z with (4^Z.of_nat (P-4))%Z.
 - replace (4*4^Z.of_nat j*4)%Z with (4^Z.of_nat (j+2))%Z.
   + apply Z.pow_le_mono_r;lia.
   + rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (4^Z.of_nat 2)%Z with 16%Z. lia.
 - replace (Z.of_nat (P-4)) with (6+Z.of_nat (P-10))%Z by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Lemma pow_ten P : 10<=P -> (p4 P=1048576*p4 (P-10))%Z.
Proof.
 intro T. rewrite !p4_eq. replace (Z.of_nat P) with (10+Z.of_nat (P-10))%Z at 1 by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Lemma six_rng P j : 976<=P -> P<=j+6 -> j<=P -> (p4 (P-10)<=Z.of_N (sixGap j)<=64*p4 P)%Z.
Proof.
 intros B L H. pose proof (pow_low P j L ltac:(lia)) as A.
 pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E. rewrite lin3xe3_num.six_val.
 assert (M:(p4 j<=p4 P)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 lia.
Qed.
Fixpoint endRes (b:nat) (gs:list N) : nat := match gs with [] => b | g::t => endRes (rN g) t end.
Lemma endRes_snoc gs g : forall b,endRes b (gs++[g])=rN g.
Proof. induction gs as [|a gs IH];intro b;[reflexivity|]. exact (IH _). Qed.
Lemma marks r X h V gs : (1<=r)%Z -> (64<=X)%Z -> (V<=X)%Z -> Forall (fun g=>(V<=Z.of_N g<=64*X)%Z) gs ->
 forall q b s,64<=q -> (forall j,j<=length gs -> (BQ (q+j)<=V)%Z) -> margin r X KE h q b s ->
 exists d,vtrain s gs=Some d /\ margin r X KE h (q+length gs) (endRes b gs) d.
Proof.
 intros R Y VX F. induction F as [|g gs Hg F IH];intros q b s Q Co M.
 - exists s. split;[reflexivity|]. cbn [length endRes]. rewrite Nat.add_0_r. exact M.
 - pose proof (Co 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0.
   destruct (lin3xe3_bottom.mark_any r X h q b s g R M ltac:(lia) Y Q ltac:(lia) ltac:(lia)) as (d & E & D).
   destruct (IH (S q) (rN g) d ltac:(lia)) as (e & E1 & D1).
   + intros j J. replace (S q+j) with (q+S j) by lia. apply Co. cbn [length]. lia.
   + exact D.
   + exists e. cbn [vtrain length endRes]. rewrite E. split;[exact E1|]. replace (q+S (length gs)) with (S q+length gs) by lia. exact D1.
Qed.
Lemma size_facts P : 976<=P -> exists w,(p4 P=1048576*w /\ w=p4 (P-10) /\ 1000000*Z.of_nat P<=w /\ 32*p4 P<=3*lin3e227_upper.tollL P+100*Z.of_nat P /\ 3*lin3e227_upper.tollL P<=32*p4 P+100*Z.of_nat P /\ Z.of_N (sixGap P)=8*p4 P-2)%Z.
Proof.
 intro Big.
 exists (p4 (P-10)). split;[exact (pow_ten P ltac:(lia))|]. split;[reflexivity|].
 pose proof (pow4_L P) as L0. rewrite <-p4_eq,p4S' in L0.
 pose proof (lin3e108_end.UKg_gen P ltac:(lia)) as U0. pose proof (lin3xe3_num.kap_small P) as K0. rewrite <-lin3xe3_num.toll_U in U0. rewrite lin3xe3_num.six_val.
 split.
 - rewrite p4_eq. replace (Z.of_nat (P-10)) with (14+Z.of_nat (P-24))%Z by lia. rewrite Z.pow_add_r by lia. change (4^14)%Z with 268435456%Z.
   pose proof (lin3e38_lvk.p4_lin (P-24) ltac:(lia)). lia.
 - lia.
Qed.
Section Read.
Variables (P K:nat) (x:Z).
Hypothesis Big : 976<=P.
Hypothesis Hi : (100*x<=1066*4^Z.of_nat P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation t := (Z.to_N (3*D+14)).
Local Notation g := (Z.to_N (Z.of_N (sixGap P)-4*D-12)).
Definition leadU : list N := sixGap P::lin3e108_l1.leanGs K (P-K-1) t.
Lemma k_low : P<=K+5.
Proof.
 destruct (le_lt_dec P (K+5)) as [H|H];[exact H|exfalso].
 destruct (size_facts P Big) as (w & E & Ew & Wp & T1 & T2 & _).
 pose proof (lin3e108_end.UKg_gen K ltac:(lia)) as U0.
 pose proof (pow4_L K) as L0. rewrite <-p4_eq,p4S' in L0.
 assert (M:(4096*p4 K<=p4 P)%Z).
 { rewrite !p4_eq. change 4096%Z with (4^6)%Z. rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 rewrite <-(lin3xe3_num.toll_U P) in Dk. rewrite <-p4_eq in Hi. lia.
Qed.
Lemma rear_shape a b T : trailRuns [sixGap P] (lin3exi_walk.leanRear P x K a b T)=trailRuns leadU (runsA K (Some g) (runsA P a (runsB P b T))).
Proof. reflexivity. Qed.
End Read.
(* The first marker g of a rear, from KE at size q or from KV at size q+1: the register goes on with g's residue at size q+1. *)
Lemma mark_first x mg P w g q s : lin3f10_guard.rOK mg -> 128<=P -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> (BQ q<=w)%Z -> (BQ (S q)<=w)%Z -> (w<=p4 P)%Z -> (w<=Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xu3_core.frontX x mg P q s ->
 exists a,vmk s g=Some a /\ margin (mg+1) (p4 (Pnx P)) KE x (S q) (rN g) a.
Proof.
 intros R0 L Q C0 C1 Wp [G1 G2] H. assert (R:(1<=mg+1)%Z) by (unfold lin3f10_guard.rOK in R0;lia). assert (EC:Pnx P=4*P+8) by reflexivity.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia). pose proof (lin3e714_train.big_price (Pnx P) ltac:(lia)) as X1.
 pose proof (fun j n b0=>lin3f23_read.lift_any mg (p4 P) (Pnx P) j x n b0 s R0 ltac:(rewrite p4_eq;apply Z.pow_nonneg;lia)) as Up. destruct H as [H|H].
 - exact (lin3xe3_bottom.mark_any (mg+1) (p4 (Pnx P)) x q 3 s g R (Up KE q 3 ltac:(lia) H) ltac:(lia) X1 ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (lin3e714_step.rejoin_any (mg+1) (p4 (Pnx P)) x (S q) s g R X1 ltac:(lia) ltac:(lia) (Up KV (S q) 3 ltac:(lia) H) ltac:(lia) ltac:(lia)).
Qed.
(* The start of a rear read by the next register, from either front and at either head digit x: gaps that end on residue 2, the six train of size K, a payment r0.
   w is any number that no register size below the limit exceeds. *)
Theorem lead_read x mg P w g0 gs K r0 q s : lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> 128<=P -> (w<=p4 P)%Z -> (forall y,y<=limit P -> (BQ y<=w)%Z) ->
 Forall (fun g=>(w<=Z.of_N g<=64*p4 (Pnx P))%Z) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=4*P -> (w<=Z.of_N r0<=64*p4 (Pnx P))%Z ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+(length (g0::gs)+K+3)<=limit P -> lin3xu3_core.frontX x mg P q s ->
 exists e,vobj s (OA ((g0::gs)++dtsN K) r0)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV x (q+(length (g0::gs)+K+3)) (rN r0) e.
Proof.
 intros R0 R1 L Wp Co Fit Last Kb Rf Q Lim H. set (C:=Pnx P) in *. assert (EC:C=4*P+8) by reflexivity. cbn [length] in *.
 assert (R:(1<=mg+1)%Z) by (unfold lin3f10_guard.rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia). pose proof (lin3e714_train.big_price C ltac:(lia)) as X1.
 pose proof (Co q ltac:(lia)) as C0. pose proof (Co (S q) ltac:(lia)) as C1. assert (LC:limit P<=limit C) by (unfold limit;apply Nat.pow_le_mono_l;lia).
 pose proof (Forall_inv Fit) as F0. pose proof (Forall_inv_tail Fit) as Fl.
 destruct (mark_first x mg P w g0 q s R0 L ltac:(lia) C0 C1 Wp F0 H) as (a & E0 & H0).
 destruct (marks (mg+1) (p4 C) x w gs R X1 ltac:(lia) Fl (S q) (rN g0) a ltac:(lia) ltac:(intros j J;apply Co;lia) H0) as (s1 & E1 & H1).
 pose proof (Last 0) as Lr. cbn [endRes] in Lr. rewrite Lr in H1.
 destruct (scale_six (mg+1) C KE x K R ltac:(lia) ltac:(discriminate) ltac:(lia) (S q+length gs) s1 ltac:(lia) ltac:(lia) H1) as (s2 & E2 & H2).
 pose proof (Co (S q+length gs+K) ltac:(lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) KE x (S q+length gs+K) s2 r0 KV x (3+(S q+length gs+K)) R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H2 ltac:(lia) ltac:(lia) eq_refl) as (s3 & E3 & H3).
 exists s3. split;[cbn [vobj app vtrain];rewrite E0,vtrain_app,E1,E2;exact E3|]. replace (q+(S (length gs)+K+3)) with (3+(S q+length gs+K)) by lia. exact H3.
Qed.
End lin3exi_bottom.

Module lin3xt2_read.
(* The lean rear has gaps (tail_shape, tail_ok) and an optional word (wordOK). The reading itself is lin3yb1_mread.read_even.
   Any drop scale K, any big slot gap G, contact AP < x <= 10.66 X (X = 4^P).
   No fee behind the rest gap.  No word (C = 0 mod 4): front FV, size + P+5.  A word (C = 2 mod 4): front F1, size + 3P+8+h for head digit h.
   The register may arrive with front FE at size q or with front FV at size S q (the two ends of lin3v13_scan.rewind_v), and both are read alike. *)
Import lin3e105_skel lin3e227_upper lin3e525_tick lin3e93_sweep lin3f27_link.
Local Notation endRes := lin3exi_bottom.endRes.
Local Opaque p4.
Section Read.
Variables (P K:nat) (x:Z).
Hypothesis Big : 976<=P.
Hypothesis Lo : (3*lin3e227_upper.tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Hypothesis Hi : (100*x<=1066*4^Z.of_nat P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation t := (Z.to_N (3*D+14)).
Definition tailGs : list N := lin3e108_l1.leanGs K (P-K-1) t.
Lemma low_k : P<=K+5.
Proof. exact (lin3exi_bottom.k_low P K x Big Hi KP Dk). Qed.
Lemma tail_shape : length tailGs=P-K+1 /\ (forall b,endRes b tailGs=2).
Proof.
 unfold tailGs,lin3e108_l1.leanGs. split.
 - rewrite length_app,length_map,length_rev. unfold lin3e24_law.frB. rewrite length_map,length_seq. cbn [length]. lia.
 - intro b. rewrite (app_assoc _ [_] [_]:_ ++ [(t-2)%N;N.of_nat (6*Lp K)]=_). rewrite lin3exi_bottom.endRes_snoc,lin3xe3_bottom.six_as. exact (lin3e111_int.six_res K).
Qed.
Lemma tail_ok : Forall (fun h=>(p4 (P-10)<=Z.of_N h<=64*p4 P)%Z) tailGs /\ length tailGs=P-K+1 /\ (forall b,endRes b tailGs=2).
Proof.
 pose proof low_k as KL. destruct (lin3exi_bottom.size_facts P Big) as (w & E & Ew & Wp & T1 & T2 & _). rewrite <-p4_eq in Lo,Hi.
 split;[|exact tail_shape]. unfold tailGs,lin3e108_l1.leanGs.
 - apply Forall_app. split.
   + rewrite Forall_map. apply Forall_rev. unfold lin3e24_law.frB. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     replace (N.of_nat (6*Lp (K+i)+2)-2)%N with (sixGap (K+i)) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3exi_bottom.six_rng P (K+i) Big ltac:(clear - I KL KP;lia) ltac:(clear - I KP;lia)).
   + constructor;[rewrite <-Ew;lia|]. constructor;[|constructor]. rewrite lin3xe3_bottom.six_as. exact (lin3exi_bottom.six_rng P K Big ltac:(lia) ltac:(lia)).
Qed.
Variable (G:N).
(* what may stand behind the rest gap: nothing (front FV), or the saved word (front F1) *)
Definition wordOK (b:option N) : Prop := match b with
 | None => rN G=3
 | Some sv => rN G=1 /\ lin3e723_intro.priceB P sv /\ lin3e39_sz.ChSz P /\ lin3e723_intro.residueB P sv=3 end.
End Read.
End lin3xt2_read.

Module lin3xx3_fit.
(* The reading of the ladder's tape with the floor 4^f, f any index with thinF P <= 4^f (lin3xw8b_num.cost_F: the cost of a register is polynomial in P). *)
(* the floor f: every register size the walk meets costs at most 4^f *)
Import lin3v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3e77_real lin3e105_skel lin3f10_guard lin3f23_read lin3e714_step lin3e131_foldw lin3e136_foldv
 lin3e714_train lin3e714_reserve lin3i03_meter lin3b2_rle lin3e20_zone lin3e111_marg lin3e107_cfold lin3b1_jump lin3e51_wakef lin3e123_tg lin3e93_sweep
 lin3xu3_core.
Local Opaque p4 BQ.
Definition floorOK P f : Prop := 512<=P /\ 128<=f /\ f<=P/2 /\ (lin3xw8b_num.thinF P<=p4 f)%Z.
Definition fitF P f (g:N) : Prop := (p4 f<=Z.of_N g<=64*p4 (Pnx P))%Z.
Lemma floor_le P f : floorOK P f -> (p4 f<=p4 P)%Z.
Proof. intros (A & _ & B & _). apply lin3x11_debris.p4_mono. pose proof (Nat.Div0.div_le_upper_bound P 2 P ltac:(lia)). lia. Qed.
Lemma cost_f P f q : floorOK P f -> q<=limit P -> (BQ q<=p4 f)%Z.
Proof. intros (_ & _ & _ & F) Q. pose proof (lin3xw8b_num.cost_F P q Q). lia. Qed.
(* A marker advances either register by one pair. Even when the
   incoming digit is unknown, its cost is at most BQ q. *)
Lemma label_step k h r P f q c s g :
  k<>KV -> (1<=r)%Z -> floorOK P f -> 64<=q<=limit P ->
  margin r (p4 (Pnx P)) k h q c s -> fitF P f g ->
  exists a, vmk s g=Some a /\ margin r (p4 (Pnx P)) k h (S q) (rN g) a.
Proof.
  intros K R Fo [Q U] H [L G]. pose proof Fo as (P0 & F0 & _).
  pose proof (cost_f P f q Fo U). pose proof (big_price f F0).
  refine (marker_any _ _ _ _ _ _ _ g R (big_price (Pnx P) ltac:(unfold Pnx;lia)) Q K H _ G).
  unfold mkGc. destruct k,c as [|[|[|[|[|c]]]]];lia.
Qed.
Lemma labels_tail k h r P f ms :
  k<>KV -> (1<=r)%Z -> floorOK P f -> Forall (fitF P f) ms ->
  forall q c s G, 64<=q -> q+length ms<=limit P ->
  margin r (p4 (Pnx P)) k h q c s -> fitF P f G -> rN G=0 ->
  exists o l a, StepM s o l a /\ margin r (p4 (Pnx P)) k h (S (q+length ms)) 0 a /\
    forall T, den (trailRuns (ms++[G]) T) 0inf=o (den T 0inf).
Proof.
  intros K R Fo All. induction All as [|g gs Hg All IH]; intros q c s G Q U H Fit E;
    cbn [length] in U |- *.
  - destruct (label_step k h r P f q c s _ K R Fo ltac:(lia) H Fit) as (a & V & M).
    do 2 eexists. exists a. split;[exact (vitemVM_ok s (VW (WM G)) a V)|].
    rewrite E in M. rewrite Nat.add_0_r. split;[exact M|]. intro T. reflexivity.
  - destruct (label_step k h r P f q c s _ K R Fo ltac:(lia) H Hg) as (a & V & M).
    destruct (IH (S q) _ a G ltac:(lia) ltac:(lia) M Fit E) as (o & l & u & Step & A & D).
    do 2 eexists. exists u. split;[exact (StepM_trans _ _ _ _ _ _ _ (vitemVM_ok s (VW (WM g)) a V) Step)|].
    replace (q+S (length gs)) with (S q+length gs) by lia. split;[exact A|].
    intro T. cbn [app trailRuns den]. rewrite D. reflexivity.
Qed.

(* Only the first marker can be entered on KV. It rejoins KE with
   the same pair count as a KE entry one pair earlier. *)
Definition entryB (b:bool) x mg P q s :=
  if b then at0 x mg P F1 q s else frontX x mg P q s.
Lemma marks_prefix (b:bool) x mg P f m0 ms G q s :
  floorOK P f -> rOK mg -> Forall (fitF P f) (m0::ms) -> fitF P f G -> rN G=0 ->
  Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> S q+length ms<=limit P -> entryB b x mg P q s ->
  exists o l a, StepM s o l a /\
    margin (mg+1) (p4 (Pnx P)) (if b then K1 else KE) (if b then 1-x else x) (S (S q+length ms)) 0 a /\
    forall T, den (trailRuns ((m0::ms)++[G]) T) 0inf=o (den T 0inf).
Proof.
  intros Fo R All Fit E Q U H. inversion_clear All as [|? ? Hm Rest].
  assert (Q0:64<=q) by (pose proof (proj1 Fo);unfold Pnx in Q;lia).
  assert (R1:(1<=mg+1)%Z) by (unfold rOK in R;lia).
  assert (Start:exists a,vmk s m0=Some a /\
    margin (mg+1) (p4 (Pnx P)) (if b then K1 else KE) (if b then 1-x else x) (S q) (rN m0) a).
  { destruct b.
    - pose proof (lift_any mg (p4 P) (Pnx P) K1 (1-x) q 3 s R (p4_nonneg P) ltac:(lia) H) as V.
      exact (label_step K1 (1-x) _ P f q _ _ _ ltac:(discriminate) R1 Fo ltac:(lia) V Hm).
    - exact (lin3exi_bottom.mark_first x mg P (p4 f) m0 q s R ltac:(pose proof (proj1 Fo);lia) Q
        (cost_f P f q Fo ltac:(lia)) (cost_f P f (S q) Fo ltac:(lia)) (floor_le P f Fo) Hm H). }
  destruct Start as (a & V & M).
  destruct (labels_tail (if b then K1 else KE) _ _ P f ms ltac:(destruct b;discriminate) R1 Fo Rest (S q) _ a G
    ltac:(lia) U M Fit E) as (o & l & u & Step & A & D).
  do 2 eexists. exists u. split;[exact (StepM_trans _ _ _ _ _ _ _ (vitemVM_ok s (VW (WM m0)) a V) Step)|].
  split;[exact A|]. intro T. cbn [app trailRuns den]. rewrite D. reflexivity.
Qed.
Lemma half_floor P : 512<=P -> floorOK P (P/2).
Proof. intro L. split;[exact L|]. split;[pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia|]. split;[lia|]. pose proof (lin3xw8b_num.F_half P L). pose proof (p4_nonneg (P/2)). lia. Qed.
(* one gap of residue 3 *)
Lemma gap_step x mg P G y s : rOK mg -> rOK (mg+1) -> 512<=P -> rN G=3 -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+1<=limit P -> frontX x mg P y s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) KE x (y+1) 3 e /\ forall X,den (trailRuns [G] X) 0inf=o (den X 0inf).
Proof.
 intros R0 _ L G3 Gb Y Lim H. pose proof (floor_le P (P/2) (half_floor P L)) as Hf. pose proof (cost_f P (P/2) y (half_floor P L) ltac:(lia)). pose proof (cost_f P (P/2) (S y) (half_floor P L) ltac:(lia)).
 destruct (lin3exi_bottom.mark_first x mg P (p4 P) G y s R0 ltac:(lia) Y ltac:(lia) ltac:(lia) (Z.le_refl _) Gb H) as (a & E & V). rewrite G3 in V.
 do 2 eexists. exists a. split;[exact (vitemVM_ok s (VW (WM G)) a E)|]. split;[rewrite Nat.add_1_r;exact V|]. intro X. reflexivity.
Qed.
Lemma gap_reads x mg P G : rOK mg -> rOK (mg+1) -> 512<=P -> rN G=3 -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> lin3xu3_core.readG (frontX x mg P) x 1 1 P mg lin3f27_link.FE (trailRuns [G]).
Proof. intros R0 R1 L G3 Gb y s Lo Hi H. destruct (gap_step x mg P G y s R0 R1 L G3 Gb Lo Hi H) as (o & l & e & S1 & M & D). exists o,l,e,(y+1). split;[exact S1|]. split;[exact M|]. split;[lia|]. split;[lia|exact D]. Qed.
(* A direct fit differs between sides only in the top level used to
   compute the available space. The exit on both sides is K1, head 1-x. *)
Local Notation topB := lin3xw2_room.topB.
Local Notation needB := lin3xw2_room.needB.
Local Notation room_side := lin3xw8b_num.room_side.
Lemma direct_word (b:bool) x mg P f p g r q s :
  let d:=(if b then 0 else x) in
  d<=1 -> rOK mg -> floorOK P f -> f<=p -> p+1<=Pnx P -> room_side b P p g r ->
  66<=q -> q+p+1<=limit P ->
  margin mg (p4 (Pnx P)) (if b then K1 else KE) (if b then 1-x else x) q 0 s ->
  exists a, StepM s (fun t=>fzB p ([S0]^^(N.to_nat g) *> t)) (length (fzBL p (N.to_nat g))) a /\
    margin mg (p4 (Pnx P)) K1 (1-x) (q+p+2+d) r a.
Proof.
  intros d D R Fo Pf Pp (Gb & Gr & Gp) Q U H.
  pose proof Fo as (L & F0 & _). pose proof (big_price f F0).
  assert (L1:128<=Pnx P) by (unfold Pnx;lia).
  assert (Six:(BQ q<=Z.of_N (6*LpN (topB b p)) /\ Z.of_N (6*LpN (topB b p))+40<=32*p4 (Pnx P))%Z).
  { assert (Z0:f<=S (topB b p)<=Pnx P) by (unfold topB;destruct b;lia).
    pose proof (lin3e35_hcr.pow4_L (topB b p)) as E. rewrite <-p4_eq in E.
    pose proof (lin3x11_debris.p4_mono _ _ (proj1 Z0)).
    pose proof (lin3x11_debris.p4_mono _ _ (proj2 Z0)).
    pose proof (cost_f P f q Fo ltac:(lia)). lia. }
  pose proof (lin3xw8b_num.cost_F P (q+p+d) ltac:(lia)) as B.
  destruct b; cbn [topB needB] in Six,Gb,Gr,Gp; cbn in d; unfold d in B.
  - rewrite Nat.add_0_r in B. assert (Cg:lin3e126_foldz.bchkG p g=true).
    { pose proof (lin3xw2_room.need_cells true p ltac:(lia)) as N0. cbn [topB needB] in N0.
      unfold lin3e126_foldz.bchkG. rewrite lin3e0_fastphi.LpF_eq,LpN_eq.
      rewrite !Bool.andb_true_iff,Nat.leb_le,!N.leb_le. lia. }
    pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)).
    destruct (lin3v07_marg.short_word mg (Pnx P) p (1-x) q 0 s g R L1 ltac:(lia)
      Q ltac:(lia) (proj1 Six) (proj2 Six) Cg ltac:(lia) (or_introl eq_refl) H) as (a & E & M).
    exists a. rewrite Gr in M. unfold d. rewrite Nat.add_0_r. split;[exact (lin3v07_marg.vshort_okL _ _ _ _ E)|exact M].
  - destruct (frozen_margin mg (Pnx P) x q 0 s p g (proj1 R) L1 ltac:(lia) ltac:(lia)
      (proj1 Six) (proj2 Six) Gb ltac:(replace (q+x+p) with (q+p+x) by lia;lia) H) as (a & E & M).
    exists a. rewrite Gr in M. replace (q+p+2+d) with (q+x+p+2) by lia.
    split;[exact (lin3xu4_word.frozen_ok _ _ _ _ E)|exact M].
Qed.

Theorem read_dropsB (b:bool) x mg P f m0 ms p G g r q s :
  (if b then 0 else x)<=1 -> floorOK P f -> rOK mg -> rOK (mg+1) ->
  Forall (fitF P f) (m0::ms) -> fitF P f G -> rN G=0 ->
  f<=p -> p+length (m0::ms)=2*P+3 -> room_side b P p g r ->
  Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+2*P+13<=limit P -> entryB b x mg P q s ->
  exists o l e, StepM s o l e /\
    margin (mg+1) (p4 (Pnx P)) K1 (1-x) (q+2*P+6+(if b then 0 else x)) r e /\
    forall T, den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g)::T)) 0inf=o (den T 0inf).
Proof.
  intros D Fo R0 R1 All Hg G0 Ph Sum Rm Q Lim H. cbn [length] in Sum.
  destruct (marks_prefix b x mg P f m0 ms G q s Fo R0 All Hg G0 Q ltac:(lia) H)
    as (o & l & u & S1 & M & A).
  pose proof Fo as (L & F & _). unfold Pnx in Q.
  destruct (direct_word b x (mg+1) P f p g r (S (S q+length ms)) u D R1 Fo Ph
    ltac:(unfold Pnx;lia) Rm ltac:(lia) ltac:(lia) M) as (a & S2 & Ma).
  do 2 eexists. exists a. split;[exact (StepM_trans _ _ _ _ _ _ _ S1 S2)|]. split.
  - replace (q+2*P+6) with (S (S q+length ms)+p+2) by lia. exact Ma.
  - intro T. rewrite A,sRuns_den,WOv_fzB by lia. reflexivity.
Qed.

(* the rest g1 of a fee holds the word of size p; what is left has residue r and is at least thinF P (lin3xv7_num.roomAt asks for 4^P) *)
Definition roomT P p (g1:N) (r:nat) : Prop := (lin3v07_zero.bnE p<=g1)%N /\ rN (g1-lin3v07_zero.bnE p)=r /\ (lin3xw8b_num.thinF P<=Z.of_N (g1-lin3v07_zero.bnE p)<=64*p4 (Pnx P))%Z.
Lemma room_thin P f p g1 r : floorOK P f -> lin3xv7_num.roomAt P p g1 r -> roomT P p g1 r.
Proof. intros Fo (A & B & C). pose proof (floor_le P f Fo). destruct Fo as (_ & _ & _ & F4). split;[exact A|]. split;[exact B|lia]. Qed.
(* The next pass reads the tape of a ladder from the register in front (KE of residue 3, or KV one size larger) to K1 with the other head digit.
   Labels and word take 2P + 3 together on every rung, so the growth is 2P + 6 + x, the same for every j. *)
(* The tape under a cascade of any kind: j + 1 labels ws, the token, the word of size q + n + 2 and the rest of the fee, which holds that word. *)
Theorem tape_read x mg P f j ws q n T g r y s : x<=1 -> floorOK P f -> j+f<=P -> length ws=S j -> 1<=n<=P -> q=P-j+(P-n) ->
 Forall (fitF P f) (List.map (fun m=>Z.to_N (m-2)) ws) -> fitF P f (Z.to_N (lin3e775_walk.shortToken q n T-2)) -> rN (Z.to_N (lin3e775_walk.shortToken q n T-2))=0 ->
 roomT P (2*P+2-j) (lin3xv7_num.restRung g q n T) r -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+2*P+13<=limit P -> frontX x mg P y s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x) (y+2*P+6+x) r e /\
  forall R,den (trailRuns (lin3xu2_row.dropped ws (lin3e775_walk.shortToken q n T)) (lin3xu2_row.shortTape g R q n T)) 0inf=o (den R 0inf).
Proof.
 intros X01 Fo Jf Len N Q All Tk T0 Rm R0 R1 Y Lim Fr. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. destruct ws as [|w ws];[discriminate|]. cbn [List.map length] in *.
 replace (q+n+3) with (S (2*P+2-j)) by lia.
 exact (read_dropsB false x mg P f _ _ (2*P+2-j) _ _ r y s X01 Fo R0 R1 All Tk T0 ltac:(lia) ltac:(cbn [length];rewrite length_map;lia) Rm Y Lim Fr).
Qed.
End lin3xx3_fit.
