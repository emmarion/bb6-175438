(* lin3exi_bottom (exploration): the fold reading of the LEAN rear off the line, contact 8.67 X <= x <= 10.66 X (X = 4^P), any drop scale K >= P-5.
   Date 3 mod 4 (fee and word behind train P): front FE -> F1, size + 4P+10, the same numbers as lin3xe3_bottom.bottom_lean2.
   Date 1 mod 4 (fee, no word): front FE -> FV, size + 2P+7. *)
From L3 Require lin3e786_switch lin3k_phi lin3e108_end lin3b1_jump lin3b2_rle lin3e0_fastphi lin3e12_place lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e17_val lin3e35_hcr lin3e42_fast lin3e525_tick lin3e573_order lin3e671_law lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e723_train lin3e93_sweep lin3f23_read lin3f27_link lin3f79_base lin3h97_link lin3i06_rear lin3i24_pair lin3i24_root lin3xe3_num lin3xe3_tow lin3xe3_walk lin3xe3_root lin3xe3_bottom lin3exi_walk lin3exi_root lin3e766_lean lin3e108_l1 lin3e24_law lin3v10_slot lin3i42_link lin3e716_rear lin3e675_drop lin3e695_drop lin3e695_base lin3e257_measured lin3x05_guard lin3e41_tow lin3x05_one lin3e720_law lin3e720_land.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation LpN := lin3b1_jump.LpN.
Local Notation Lp := lin3k_phi.Lp.
Local Notation overrun := lin3xe3_num.overrun.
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
 intros B L H. pose proof (pow_low P j L ltac:(lia)) as A. pose proof (pow_ten P ltac:(lia)) as T.
 pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E. rewrite lin3xe3_num.six_val.
 assert (M:(p4 j<=p4 P)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 assert (Pos:(1<=p4 (P-10))%Z) by (rewrite p4_eq;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P-10)) ltac:(lia) ltac:(lia));lia). lia.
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
Hypothesis Lo : (867*4^Z.of_nat P<=100*x)%Z.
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
 pose proof (lin3e108_end.UKg_gen K ltac:(lia)) as U0. pose proof (lin3xe3_num.kap_small K) as K0.
 pose proof (pow4_L K) as L0. rewrite <-p4_eq,p4S' in L0.
 assert (M:(4096*p4 K<=p4 P)%Z).
 { rewrite !p4_eq. change 4096%Z with (4^6)%Z. rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 rewrite <-(lin3xe3_num.toll_U P) in Dk. rewrite <-p4_eq in Hi. lia.
Qed.
Lemma lead_ok : Forall (fun h=>(p4 (P-10)<=Z.of_N h<=64*p4 P)%Z) leadU /\ length leadU=P-K+2 /\ (forall b,endRes b leadU=2).
Proof.
 pose proof k_low as KL. destruct (size_facts P Big) as (w & E & Ew & Wp & T1 & T2 & _). rewrite <-p4_eq in Lo,Hi.
 unfold leadU,lin3e108_l1.leanGs. split;[|split].
 - constructor;[exact (six_rng P P Big ltac:(lia) (le_n _))|]. apply Forall_app. split.
   + rewrite Forall_map. apply Forall_rev. unfold lin3e24_law.frB. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     replace (N.of_nat (6*Lp (K+i)+2)-2)%N with (sixGap (K+i)) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (six_rng P (K+i) Big ltac:(lia) ltac:(lia)).
   + constructor;[rewrite <-Ew;lia|]. constructor;[|constructor]. rewrite lin3xe3_bottom.six_as. exact (six_rng P K Big ltac:(lia) ltac:(lia)).
 - cbn [length]. rewrite length_app,length_map,length_rev. unfold lin3e24_law.frB. rewrite length_map,length_seq. cbn [length]. lia.
 - intro b. cbn [endRes]. rewrite (app_assoc _ [_] [_]:_ ++ [(t-2)%N;N.of_nat (6*Lp K)]=_). rewrite endRes_snoc,lin3xe3_bottom.six_as. exact (lin3e111_int.six_res K).
Qed.
Lemma rest_ok : (p4 (P-10)<=Z.of_N g<=64*p4 P)%Z /\ rN g=2.
Proof.
 destruct (size_facts P Big) as (w & E & Ew & Wp & T1 & T2 & S0). rewrite <-p4_eq in Lo,Hi. rewrite <-Ew.
 split;[lia|]. unfold rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
 pose proof (lin3e111_int.six_res P) as R. unfold rN in R. apply (f_equal Z.of_nat) in R.
 rewrite N_nat_Z,N2Z.inj_mod in R. change (Z.of_N 4) with 4%Z in R. fold (sixGap P) in R.
 replace (Z.of_N (sixGap P)-4*D-12)%Z with (Z.of_N (sixGap P)+(-D-3)*4)%Z by ring.
 rewrite Z_mod_plus_full. exact R.
Qed.
Lemma rear_shape a b T : trailRuns [sixGap P] (lin3exi_walk.leanRear P x K a b T)=trailRuns leadU (runsA K (Some g) (runsA P a (runsB P b T))).
Proof. reflexivity. Qed.
Theorem read_unit mg fee q s :
 rOK mg -> (p4 P<=Z.of_N fee<=64*p4 (Pnx P))%Z -> Pnx P+36<=q -> q+8*P+40<=limit P -> frontAt mg P FE q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ margin (mg+1) (p4 (Pnx P)) KV 0 (q+(2*P+7)) (rN fee) e /\
  forall b T,den (trailRuns [sixGap P] (lin3exi_walk.leanRear P x K (Some fee) b T)) 0inf=obj (den (runsB P b T) 0inf).
Proof.
 intros R0 [Ya Yb] Q Lim H. set (C:=Pnx P) in *.
 destruct (size_facts P Big) as (w & EW & Ew & Wp & _). destruct lead_ok as (Fl & Ll & Lr). destruct rest_ok as (Gg & Rg). pose proof k_low as KL.
 rewrite <-Ew in Fl,Gg. set (gg:=g) in *.
 assert (R1:(1<=mg+1)%Z) by (unfold rOK in R0;lia).
 assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by lia.
 assert (Cost:forall j,j<=8*P+40 -> (BQ (q+j)<=w)%Z).
 { intros j J. pose proof (lin3xe3_bottom.fine_cost P (q+j) ltac:(lia) ltac:(lia)). lia. }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 unfold frontAt in H. cbn [fK fH] in H.
 pose proof (lift_any mg (p4 P) C _ _ q 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H0.
 destruct (marks (mg+1) (p4 C) 0 w leadU R1 Y1 ltac:(lia)
   ltac:(eapply Forall_impl;[|exact Fl];cbv beta;intros;lia) q 3 s Q64 ltac:(intros j J;apply Cost;lia) H0) as (s1 & E1 & H1).
 rewrite Ll,Lr in H1.
 destruct (scale_six (mg+1) C KE 0 K R1 ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (q+(P-K+2)) s1 ltac:(lia) ltac:(lia) H1) as (s2 & E2 & H2).
 replace (q+(P-K+2)+K) with (q+(P+2)) in H2 by lia. pose proof (Cost (P+2) ltac:(lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) KE 0 (q+(P+2)) s2 gg KV 0 (3+(q+(P+2))) R1 ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H2 ltac:(lia) ltac:(lia) eq_refl) as (s3 & E3 & H3).
 rewrite Rg in H3. replace (3+(q+(P+2))) with (q+(P+5)) in H3 by lia. pose proof (Cost (P+5) ltac:(lia)) as C3.
 pose proof (six_rng P (P-1) Big ltac:(lia) ltac:(lia)) as S1. rewrite <-Ew in S1.
 destruct (lin3xe3_bottom.rejoin_two (mg+1) (p4 C) 0 (q+(P+5)) s3 (sixGap (P-1)) R1 Y1 ltac:(lia) ltac:(lia) H3 ltac:(lia) ltac:(lia)) as (s4 & E4 & H4).
 unfold sixGap in H4. rewrite lin3e111_int.six_res in H4.
 destruct (scale_six (mg+1) C KE 0 (P-1) R1 ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (q+(P+5)) s4 ltac:(lia) ltac:(lia) H4) as (s5 & E5 & H5).
 replace (q+(P+5)+(P-1)) with (q+(2*P+4)) in H5 by lia. pose proof (Cost (2*P+4) ltac:(lia)) as C5.
 destruct (bank_end (mg+1) (p4 C) KE 0 (q+(2*P+4)) s5 fee KV 0 (3+(q+(2*P+4))) R1 ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H5 ltac:(lia) ltac:(lia) eq_refl) as (s6 & E6 & H6).
 replace (3+(q+(2*P+4))) with (q+(2*P+7)) in H6 by lia.
 assert (O1:vobj s (OA (leadU++dtsN K) gg)=Some s3).
 { cbn [vobj]. rewrite vtrain_app,E1,E2. exact E3. }
 assert (O2:vobj s3 (OA ([]++dtsN P) fee)=Some s6).
 { replace P with (S (P-1)) at 1 by lia. cbn [vobj app dtsN vtrain]. unfold sixGap in E4. rewrite E4,E5. exact E6. }
 do 2 eexists. exists s6.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O1) (lin3f79_base.full_motionL _ _ _ _ O2))|].
 split;[exact H6|].
 intros b T. rewrite rear_shape,(view_unit leadU K gg _ ltac:(lia)).
 change (runsA P (Some fee) (runsB P b T)) with (trailRuns [] (runsA P (Some fee) (runsB P b T))).
 rewrite (view_unit [] P fee _ ltac:(lia)). reflexivity.
Qed.
Theorem read_three mg fee sv q s :
 rOK mg -> lin3h97_link.pairOK P fee sv -> Pnx P+36<=q -> q+8*P+40<=limit P -> frontAt mg P FE q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ frontAt (mg+1) (Pnx P) F1 (q+4*P+10) e /\
  forall T,den (trailRuns [sixGap P] (lin3exi_walk.leanRear P x K (Some fee) (Some sv) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H.
 assert (N0:(0<=p4 (Pnx P))%Z) by exact (p4_nonneg _).
 destruct (read_unit mg fee q s R0 ltac:(lia) Q Lim H) as (o1 & l1 & s1 & Run & M & Dn). rewrite Yr in M.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 assert (WE:lin3e723_train.wideEnough P (q+(2*P+7))) by (unfold lin3e723_train.wideEnough;lia).
 destruct (lin3i24_pair.word_plain (mg+1) P (q+(2*P+7)) s1 sv ltac:(unfold rOK in R0;lia) Ch WE ltac:(lia) Pb M) as (e & X & K0).
 rewrite Rb in K0. do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.vobjXC_okL _ _ _ X))|].
 split;[unfold frontAt;cbn [fK fH];replace (q+4*P+10) with (q+(2*P+7)+2*P+3) by lia;exact K0|].
 intro T. rewrite Dn,lin3h97_link.frozen_view. reflexivity.
Qed.
End Read.
Definition leanBand k : Prop := let X:=(4^Z.of_nat (lin3e223_place.upperP k))%Z in (867*X<=100*lin3x05_guard.contact k /\ 100*lin3x05_guard.contact k<=1066*X)%Z.
Lemma band_roomy k : 7<=k -> leanBand k -> lin3exi_root.roomy k.
Proof.
 intros K (Lo & Hi). pose proof (lin3xe3_root.big_up k K) as B. rewrite <-p4_eq in Lo,Hi.
 destruct (size_facts _ B) as (w & E & _ & Wp & T1 & T2 & S0). unfold lin3exi_root.roomy,overrun. rewrite S0. lia.
Qed.
Lemma band_drop k : let d:=lin3e257_measured.lowD k 3 in let P:=lin3e223_place.upperP k in let x:=lin3x05_guard.contact k in let K:=lin3e716_rear.fall d x in
 7<=k -> lin3e671_law.rootDate k mod 2=1 -> leanBand k -> 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Proof.
 intros d P x K K7 O B. pose proof (band_roomy k K7 B) as (R1 & R2).
 pose proof (lin3exi_root.room_over P x (lin3xe3_root.big_up k K7) R2) as R3.
 destruct (proj2 (lin3e695_drop.aligned_drop d x (lin3e695_base.root_lined k K7) (lin3xe3_root.root_residue k _ K7 (lin3e671_law.root_date k K7) O) (conj R3 R1))) as (A & A2 & _).
 exact (conj A A2).
Qed.
Theorem bottom_three k U mg y e : let C:=lin3e671_law.rootDate k in let P:=lin3e223_place.upperP k in
 7<=k -> C mod 4=3 -> leanBand k -> rOK mg -> Pnx P+36<=y -> y+8*P+40<=limit P -> frontAt mg P FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt (mg+2) (Pnx P) F1 y' e' /\ y+P+3<=y'<=y+(6*P+18) /\
  den (lin3exi_root.leanBottom k U) 0inf=obj (den (lin3e786_switch.secondOut k C U) 0inf).
Proof.
 intros C P K H Bd R0 Y Lim F.
 assert (O:C mod 2=1).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). symmetry. apply (Nat.mod_unique _ 2 (2*(C/4)+1));lia. }
 pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3i24_root.third_facts k C K (lin3e671_law.root_date k K) L12 H) as (_ & Pr).
 destruct (band_drop k K O Bd) as (KP & Dk). destruct Bd as (Lo & Hi).
 destruct (read_three P _ (lin3x05_guard.contact k) (lin3xe3_root.big_up k K) Lo Hi KP Dk mg _ _ y e R0 Pr Y Lim F) as (obj & len & e' & Run & M & D).
 exists obj,len,e',(y+4*P+10). split;[exact Run|]. split.
 - refine (lin3i06_rear.margin_mono (mg+1) (mg+2) _ _ _ _ _ _ _ (p4_nonneg _) M). unfold rOK in R0. lia.
 - split;[lia|]. unfold lin3exi_root.leanBottom. fold C. rewrite (lin3i24_root.third_slots k C ltac:(lia) L12 H). exact (D _).
Qed.
Theorem bottom_one k U mg y e : let C:=lin3e671_law.rootDate k in let P:=lin3e223_place.upperP k in
 7<=k -> C mod 4=1 -> leanBand k -> rOK mg -> Pnx P+36<=y -> y+8*P+40<=limit P -> frontAt mg P FE y e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ frontAt (mg+1) (Pnx P) FV (y+2*P+7) e' /\
  den (lin3exi_root.leanBottom k U) 0inf=obj (den (lin3e786_switch.secondOut k C U) 0inf).
Proof.
 intros C P K H Bd R0 Y Lim F.
 assert (O:C mod 2=1).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). symmetry. apply (Nat.mod_unique _ 2 (2*(C/4)));lia. }
 pose proof (lin3x05_one.root_large k K) as L12.
 pose proof (lin3v10_slot.root_slots_one k C K (lin3e671_law.root_date k K) L12 H) as (G1 & G2).
 destruct (band_drop k K O Bd) as (KP & Dk). destruct Bd as (Lo & Hi).
 unfold lin3exi_root.leanBottom. fold C. rewrite (lin3v10_slot.slots_one k C L12 H) in G1,G2 |- *.
 cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in G1,G2. destruct G1 as (_ & _ & _ & Fe). injection G2 as Re.
 destruct (read_unit P _ (lin3x05_guard.contact k) (lin3xe3_root.big_up k K) Lo Hi KP Dk mg _ y e R0 Fe Y Lim F) as (obj & len & e' & Run & M & D).
 rewrite Re in M. exists obj,len,e'. split;[exact Run|]. split;[unfold frontAt;cbn [fK fH];replace (y+2*P+7) with (y+(2*P+7)) by lia;exact M|].
 exact (D None _).
Qed.
