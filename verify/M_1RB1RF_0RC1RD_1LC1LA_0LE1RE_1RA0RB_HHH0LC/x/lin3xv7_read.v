(* lin3xv7_read (lin3xv7, 2026-12-25): THE NEXT PASS READS THE LADDER'S TAPE, any number of markers.  Route free, over the shared base (lin3xs6_z_ / lin3ya8_z_: no margin cap).
   Tape: markers ms (any number, the rung j gives j + 1 of them), the token G (residue 0), the frozen child word of size p, the room g1.
   read_drops: from the register in front (KE of residue 3, or KV one size larger) to K1 with the other head digit, size q + (markers) + p + 3 + x0.
   On the ladder markers + p = 2P + 3 on every rung, so THE GROWTH IS 2P + 6 + x0, the same for every j.
   lin3xu3_core.read_child is the case of one marker.  lin3xu3_word.word_any reads the piece behind it (an older word behind a lone gap); it says nothing about this first half. *)
From L3 Require lin3f79_base lin3xv7_num.
From Coq Require Import List Lia ZArith.
From BusyCoq Require Import Individual62.
From L3 Require lin3d25_train lin3e0_fastphi lin3e111_int lin3e35_hcr lin3x11_debris.
From L3 Require Import lin3v13_slot lin3xs6_z_v13_slot lin3e735_full lin3xs6_z_e735_full lin3v07_zero lin3xs6_z_v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e77_real lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3xs6_z_e714_step lin3e131_foldw lin3e136_foldv lin3e714_train lin3xs6_z_e714_train lin3e714_reserve lin3xs6_z_e714_reserve lin3i03_meter lin3b2_rle lin3e20_zone lin3e111_marg lin3e107_cfold lin3f79_pot lin3xb8_zeron lin3ya8_z_xb8_zeron.
From L3 Require Import lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons.
From L3 Require Import lin3e131_tgw lin3e735_band.
From L3 Require Import lin3e707_train lin3e723_word lin3e39_sz lin3e123_tg lin3e731_render lin3e93_sweep.
From L3 Require lin3xu3_num.
Import ListNotations.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3xu3_core.
From L3 Require Import lin3ya8_z_xu3_core.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Definition markFit P (g:N) : Prop := (p4 (P/2)<=Z.of_N g<=64*p4 (Pnx P))%Z.
Lemma half_le P : (p4 (P/2)<=p4 P)%Z.
Proof. apply lin3x11_debris.p4_mono. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma marks_run x r P ms : (1<=r)%Z -> 512<=P -> Forall (markFit P) ms -> forall q b s,64<=q -> q+length ms<=limit P -> margin r (p4 (Pnx P)) KE x q b s ->
 forall G,markFit P G -> rN G=0 -> S (q+length ms)<=limit P ->
 exists o l e,StepX x s o l e /\ margin r (p4 (Pnx P)) KE x (S (q+length ms)) 0 e /\ forall T,den (trailRuns (ms++[G]) T) 0inf=o (den T 0inf).
Proof.
 intros R L All. set (C:=Pnx P) in *. pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (half_le P) as Hf.
 induction All as [|m ms Hm All IH];intros q b s Q Lim H G Hg G0 Lim2.
 - pose proof (lin3xv7_num.cost_half P q L ltac:(cbn [length] in Lim;lia)) as B. unfold markFit in Hg. fold C in Hg.
   destruct (bank_marker r (p4 C) KE x q b s G R ltac:(lia) X1 Q ltac:(discriminate) H ltac:(unfold mkGc;destruct b as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));lia) ltac:(lia)) as (a & E & V).
   rewrite G0 in V. assert (It:vitemV s (VW (WM G))=Some a) by exact E.
   do 2 eexists. exists a. split;[exact (itemX x _ _ _ It)|]. split;[cbn [length];rewrite Nat.add_0_r;exact V|]. intro T. reflexivity.
 - cbn [length] in Lim,Lim2|-*. pose proof (lin3xv7_num.cost_half P q L ltac:(lia)) as B. pose proof Hm as Hm'. unfold markFit in Hm'. fold C in Hm'.
   destruct (bank_marker r (p4 C) KE x q b s m R ltac:(lia) X1 Q ltac:(discriminate) H ltac:(unfold mkGc;destruct b as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));lia) ltac:(lia)) as (a & E & V).
   assert (It:vitemV s (VW (WM m))=Some a) by exact E.
   destruct (IH (S q) _ a ltac:(lia) ltac:(lia) V G Hg G0 ltac:(lia)) as (o & l & e & S1 & M1 & D1).
   do 2 eexists. exists e. split;[exact (StepX_trans _ _ _ _ _ _ _ _ (itemX x _ _ _ It) S1)|].
   split;[replace (q+S (length ms)) with (S q+length ms) by lia;exact M1|]. intro T. cbn [app trailRuns den]. rewrite D1. reflexivity.
Qed.
Theorem read_drops x mg P m0 ms p G g1 r q s : x<=1 -> 512<=P -> rOK mg -> rOK (mg+1) -> Forall (markFit P) (m0::ms) -> markFit P G -> rN G=0 ->
 P/2<=p -> p+length (m0::ms)=2*P+3 -> lin3xv7_num.roomAt P p g1 r -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x) (q+2*P+6+x) r e /\
  forall T,den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros X01 L R0 R1 All Hg G0 Ph Sum (Gb & Gr & Gp) Q Lim H. set (C:=Pnx P) in *. cbn [length] in Sum. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia).
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (half_le P) as Hf.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=p4 (P/2))%Z) by (intros j J;apply lin3xv7_num.cost_half;[exact L|lia]).
 inversion_clear All as [|? ? Hm Rest]. unfold markFit in Hm. fold C in Hm.
 assert (Mk:exists a,vmk s m0=Some a /\ margin (mg+1) (p4 C) KE x (S q) (rN m0) a).
 { pose proof (Cost 0 ltac:(lia)) as S0'. rewrite Nat.add_0_r in S0'. pose proof (Cost 1 ltac:(lia)) as S1'. rewrite Nat.add_1_r in S1'. destruct H as [H|H].
   - pose proof (lift_any mg (p4 P) C KE x q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (bank_marker (mg+1) (p4 C) KE x q 3 s m0 R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)).
   - pose proof (lift_any mg (p4 P) C KV x (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (rejoin_any (mg+1) (p4 C) x (S q) s m0 R X1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E1 & H1). assert (It:vitemV s (VW (WM m0))=Some a) by exact E1.
 destruct (marks_run x (mg+1) P ms R L Rest (S q) _ a ltac:(unfold C,Pnx in Q;lia) ltac:(lia) H1 G Hg G0 ltac:(lia)) as (o1 & l1 & b & S1 & H2 & D1). fold C in H2.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 set (u:=S (S q+length ms)) in *. assert (U:u+p=q+(2*P+4)) by (unfold u;lia).
 assert (Six:(p4 (P/2)<=Z.of_N (6*LpN p))%Z /\ (Z.of_N (6*LpN p)+40<=32*p4 C)%Z).
 { pose proof (lin3e35_hcr.pow4_L p) as E. rewrite <-p4_eq,p4S' in E. pose proof (lin3x11_debris.p4_mono p C ltac:(unfold C,Pnx;lia)) as M1. pose proof (lin3x11_debris.p4_mono (P/2) p Ph) as M2.
   pose proof (big_price p ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia)) as F. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia. }
 pose proof (Cost (2+length ms) ltac:(lia)) as B1. replace (q+(2+length ms)) with u in B1 by (unfold u;lia).
 pose proof (Cost (2*P+4) ltac:(lia)) as B2. pose proof (Cost (2*P+5) ltac:(lia)) as B3.
 destruct (child_word x (mg+1) C p u b g1 X01 R1 ltac:(unfold C,Pnx;lia) ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));unfold C,Pnx;lia) ltac:(unfold C,Pnx in Q;lia)
   ltac:(lia) ltac:(lia) (proj2 Six) Gb ltac:(rewrite U;lia) ltac:(replace (u+p+1) with (q+(2*P+5)) by lia;lia) H2) as (l2 & c & S4 & H3).
 rewrite Gr in H3.
 do 2 eexists. exists c. split;[exact (StepX_trans _ _ _ _ _ _ _ _ (itemX x _ _ _ It) (StepX_trans _ _ _ _ _ _ _ _ S1 S4))|].
 split;[replace (q+2*P+6+x) with (u+p+2+x) by lia;exact H3|].
 intro T. cbn [app trailRuns den]. rewrite D1,sRuns_den. rewrite WOv_fzB by (pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia). reflexivity.
Qed.
