(* lin3xx3_fit (lin3xx3, 2026-12-25): lin3xv7_read.marks_run / read_drops with the floor 4^f in place of 4^(P/2), f any index with thinF P <= 4^f (lin3xw8b_num.cost_F: the cost of a register is polynomial in P).
   Made by work/lin3xx3/gen.py; only the bound changed. *)
From L3 Require lin3f79_base lin3xv7_num lin3xw8b_num.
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
(* the floor f: every register size the walk meets costs at most 4^f *)
Definition floorOK P f : Prop := 512<=P /\ 128<=f /\ f<=P/2 /\ (lin3xw8b_num.thinF P<=p4 f)%Z.
Definition fitF P f (g:N) : Prop := (p4 f<=Z.of_N g<=64*p4 (Pnx P))%Z.
Lemma floor_le P f : floorOK P f -> (p4 f<=p4 P)%Z.
Proof. intros (A & _ & B & _). apply lin3x11_debris.p4_mono. pose proof (Nat.Div0.div_le_upper_bound P 2 P ltac:(lia)). lia. Qed.
Lemma cost_f P f q : floorOK P f -> q<=limit P -> (BQ q<=p4 f)%Z.
Proof. intros (_ & _ & _ & F) Q. pose proof (lin3xw8b_num.cost_F P q Q). lia. Qed.
Lemma marks_run x r P f ms : (1<=r)%Z -> floorOK P f -> Forall (fitF P f) ms -> forall q b s,64<=q -> q+length ms<=limit P -> margin r (p4 (Pnx P)) KE x q b s ->
 forall G,fitF P f G -> rN G=0 -> S (q+length ms)<=limit P ->
 exists o l e,StepX x s o l e /\ margin r (p4 (Pnx P)) KE x (S (q+length ms)) 0 e /\ forall T,den (trailRuns (ms++[G]) T) 0inf=o (den T 0inf).
Proof.
 intros R Fo All. pose proof Fo as (L & Fl1 & Fl2 & _). set (C:=Pnx P) in *. pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (floor_le P f Fo) as Hf.
 induction All as [|m ms Hm All IH];intros q b s Q Lim H G Hg G0 Lim2.
 - pose proof (cost_f P f q Fo ltac:(cbn [length] in Lim;lia)) as B. unfold fitF in Hg. fold C in Hg.
   destruct (bank_marker r (p4 C) KE x q b s G R ltac:(lia) X1 Q ltac:(discriminate) H ltac:(unfold mkGc;destruct b as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));lia) ltac:(lia)) as (a & E & V).
   rewrite G0 in V. assert (It:vitemV s (VW (WM G))=Some a) by exact E.
   do 2 eexists. exists a. split;[exact (itemX x _ _ _ It)|]. split;[cbn [length];rewrite Nat.add_0_r;exact V|]. intro T. reflexivity.
 - cbn [length] in Lim,Lim2|-*. pose proof (cost_f P f q Fo ltac:(lia)) as B. pose proof Hm as Hm'. unfold fitF in Hm'. fold C in Hm'.
   destruct (bank_marker r (p4 C) KE x q b s m R ltac:(lia) X1 Q ltac:(discriminate) H ltac:(unfold mkGc;destruct b as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));lia) ltac:(lia)) as (a & E & V).
   assert (It:vitemV s (VW (WM m))=Some a) by exact E.
   destruct (IH (S q) _ a ltac:(lia) ltac:(lia) V G Hg G0 ltac:(lia)) as (o & l & e & S1 & M1 & D1).
   do 2 eexists. exists e. split;[exact (StepX_trans _ _ _ _ _ _ _ _ (itemX x _ _ _ It) S1)|].
   split;[replace (q+S (length ms)) with (S q+length ms) by lia;exact M1|]. intro T. cbn [app trailRuns den]. rewrite D1. reflexivity.
Qed.
Theorem read_drops x mg P f m0 ms p G g1 r q s : x<=1 -> floorOK P f -> rOK mg -> rOK (mg+1) -> Forall (fitF P f) (m0::ms) -> fitF P f G -> rN G=0 ->
 f<=p -> p+length (m0::ms)=2*P+3 -> lin3xv7_num.roomAt P p g1 r -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x) (q+2*P+6+x) r e /\
  forall T,den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros X01 Fo R0 R1 All Hg G0 Ph Sum (Gb & Gr & Gp) Q Lim H. pose proof Fo as (L & Fl1 & Fl2 & _). set (C:=Pnx P) in *. cbn [length] in Sum. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia).
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (floor_le P f Fo) as Hf.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=p4 f)%Z) by (intros j J;apply (cost_f P f);[exact Fo|lia]).
 inversion_clear All as [|? ? Hm Rest]. unfold fitF in Hm. fold C in Hm.
 assert (Mk:exists a,vmk s m0=Some a /\ margin (mg+1) (p4 C) KE x (S q) (rN m0) a).
 { pose proof (Cost 0 ltac:(lia)) as S0'. rewrite Nat.add_0_r in S0'. pose proof (Cost 1 ltac:(lia)) as S1'. rewrite Nat.add_1_r in S1'. destruct H as [H|H].
   - pose proof (lift_any mg (p4 P) C KE x q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (bank_marker (mg+1) (p4 C) KE x q 3 s m0 R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)).
   - pose proof (lift_any mg (p4 P) C KV x (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (rejoin_any (mg+1) (p4 C) x (S q) s m0 R X1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E1 & H1). assert (It:vitemV s (VW (WM m0))=Some a) by exact E1.
 destruct (marks_run x (mg+1) P f ms R Fo Rest (S q) _ a ltac:(unfold C,Pnx in Q;lia) ltac:(lia) H1 G Hg G0 ltac:(lia)) as (o1 & l1 & b & S1 & H2 & D1). fold C in H2.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 set (u:=S (S q+length ms)) in *. assert (U:u+p=q+(2*P+4)) by (unfold u;lia).
 assert (Six:(p4 f<=Z.of_N (6*LpN p))%Z /\ (Z.of_N (6*LpN p)+40<=32*p4 C)%Z).
 { pose proof (lin3e35_hcr.pow4_L p) as E. rewrite <-p4_eq,p4S' in E. pose proof (lin3x11_debris.p4_mono p C ltac:(unfold C,Pnx;lia)) as M1. pose proof (lin3x11_debris.p4_mono f p Ph) as M2.
   pose proof (big_price p ltac:(lia)) as F. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia. }
 pose proof (Cost (2+length ms) ltac:(lia)) as B1. replace (q+(2+length ms)) with u in B1 by (unfold u;lia).
 pose proof (Cost (2*P+4) ltac:(lia)) as B2. pose proof (Cost (2*P+5) ltac:(lia)) as B3.
 destruct (child_word x (mg+1) C p u b g1 X01 R1 ltac:(unfold C,Pnx;lia) ltac:(unfold C,Pnx;lia) ltac:(unfold C,Pnx in Q;lia)
   ltac:(lia) ltac:(lia) (proj2 Six) Gb ltac:(rewrite U;lia) ltac:(replace (u+p+1) with (q+(2*P+5)) by lia;lia) H2) as (l2 & c & S4 & H3).
 rewrite Gr in H3.
 do 2 eexists. exists c. split;[exact (StepX_trans _ _ _ _ _ _ _ _ (itemX x _ _ _ It) (StepX_trans _ _ _ _ _ _ _ _ S1 S4))|].
 split;[replace (q+2*P+6+x) with (u+p+2+x) by lia;exact H3|].
 intro T. cbn [app trailRuns den]. rewrite D1,sRuns_den. rewrite WOv_fzB by (lia). reflexivity.
Qed.
