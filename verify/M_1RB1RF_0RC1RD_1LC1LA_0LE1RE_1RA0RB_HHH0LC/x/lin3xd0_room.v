From L3 Require lin3b1_jump lin3e105_skel lin3e106_cons lin3e17_law lin3e20_zone lin3e227_upper lin3e271_full lin3e27_merge lin3e35_hcr lin3e35_kap lin3e38_lvk lin3e38_sz lin3e39_sz lin3e42_fast lin3e722_place lin3e722_price lin3e723_intro lin3e724_tok lin3e772_index lin3e774_residue lin3e775_bill lin3e775_seed lin3e775_walk lin3e93_sweep lin3e9_unit lin3v07_zero lin3xd0_contact lin3xd0_debris lin3xd0_row.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_sz lin3e105_skel lin3e227_upper lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e39_sz lin3e105_skel lin3e722_place lin3e723_intro lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent lin3e716_iter.rearAfter lin3e716_iter.savedCount.
From L3 Require Import lin3v07_zero lin3b1_jump lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Open Scope nat_scope.
Lemma bnE_form P : lin3e39_sz.ChSz P -> 1<=P -> (Z.of_N (lin3v07_zero.bnE (2*P+2))=8*Z.of_N (lin3b1_jump.LpN (2*P+2))+2-3*Z.of_nat (2*P+2))%Z.
Proof.
 intros (_ & K1 & _) P1. set (p:=2*P+2).
 assert (E:lin3e35_kap.kapG 1 (S p)=(N.of_nat (S p)-1)%N) by (replace (S p) with (2*P+3) by (unfold p;clear;lia);exact K1).
 change (lin3e35_kap.kapG 1 (1+p)=(N.of_nat (S p)-1)%N) in E.
 pose proof (lin3e35_kap.LpN_lin p) as D.
 rewrite lin3e35_kap.kapG_split in E by (clear - D P1;unfold p in *;lia).
 change (1+lin3e35_kap.kapG 2 p=N.of_nat (S p)-1)%N in E.
 pose proof (lin3e106_cons.Nfz_kap p ltac:(unfold p;clear;lia)) as F.
 unfold lin3v07_zero.bnE. rewrite lin3b1_jump.LpN_eq. clear - E F. lia.
Qed.
Local Open Scope Z_scope.
Lemma room_math X n l f cost bn cK s2 T A x og b c kr tl L2 :
 976<=n -> 12*n+4<=4*X -> 1000000*X<=X*X -> 3*l=4*X-1 -> 3*L2=64*(X*X)-1 -> 16*s2=X*X ->
 15*cK=8*(16*(X*X))-30*(4*X)-8 -> 4096*(X*X)-5000*X<=15*og -> kr=24*l-9*n-4 -> tl=8*l-3*n-4 ->
 f=(128*X+1)*b+og-4+4*c-kr-tl -> 0<=b -> 0<=c -> A=12*n+16+4*x -> T=24*X-A -> 15*A<=396*X ->
 cost=2048*s2*1+12-32*(X*(T+4*X+6*l-6)-cK)+6*n+12 -> bn=8*L2+2-3*(2*n+2) ->
 X<=f-4-cost-bn /\ 0<=f-4-cost.
Proof.
 intros. assert (B:0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;lia).
 assert (U:X*(4*X-A+24*X+6*l-6)>=X*(9*X+0*X)+(X*(6*X)/10)-100*X).
 { assert (D:15*(X*(4*X-A+24*X+6*l-6))>=X*(144*X)-1000*X).
   { replace (15*(X*(4*X-A+24*X+6*l-6))) with (X*(15*(28*X-A+6*l-6))) by ring.
     replace (X*(144*X)-1000*X) with (X*(144*X-1000)) by ring. apply Z.le_ge,Z.mul_le_mono_nonneg_l;lia. }
   pose proof (Z.mul_div_le (X*(6*X)) 10 ltac:(lia)). lia. }
 replace (T+4*X+6*l-6) with (4*X-A+24*X+6*l-6) in * by lia.
 pose proof (Z.div_mod (X*(6*X)) 10 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (X*(6*X)) 10 ltac:(lia)).
 replace (X*(6*X)) with (6*(X*X)) in * by ring. replace (X*(9*X+0*X)) with (9*(X*X)) in U by ring.
 assert (bn>=0 \/ bn<0) by lia. split;lia.
Qed.
Theorem short_gaps P x b c gf : lin3e42_fast.RegA P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat ->
 lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> 0<=x -> x mod 4=3 ->
 360*scale P<15*lin3e772_index.chargeAt P x -> 15*lin3e772_index.chargeAt P x<=396*scale P ->
 priceB P gf -> residueB P gf=3%nat ->
 lin3xd0_debris.shortOK P (Z.to_N (lin3e9_unit.KR P+4-3*x)) (lin3xd0_row.shortG P x) (lin3xd0_row.shortR P x (lin3e271_full.train_cost P b c)) gf.
Proof.
 intros RA Ch M4 Eb Ec X0 X3 Lo Hi Pb Rb. pose proof (proj1 RA) as R.
 destruct (lin3e724_tok.gold P b c RA M4 Eb Ec) as (Fe & F1).
 pose proof (lin3e722_place.good_fee P b c RA M4 Eb Ec) as (Fu & _). change (Z.to_N _) with (lin3e271_full.train_cost P b c) in Fu.
 set (f:=lin3e271_full.train_cost P b c) in *. set (T:=lin3e775_seed.lowStart P x).
 pose proof (lin3e38_sz.A_big P R) as Bg. pose proof (lin3e38_sz.n_A P R) as NA. pose proof (lin3e38_sz.L_A P R) as LA.
 pose proof (lin3e38_sz.KR_R P R) as KE. pose proof (lin3e38_sz.UK_R P R) as TE. pose proof (lin3e38_lvk.OG_R P R) as OG. pose proof (proj1 R) as P0.
 change (4^Z.of_nat P) with (scale P) in *. set (X:=scale P) in *.
 assert (Ae:lin3e772_index.chargeAt P x=12*Z.of_nat P+16+4*x) by reflexivity. rewrite Ae in Lo,Hi.
 assert (Te:T=24*X-(12*Z.of_nat P+16+4*x)) by reflexivity.
 assert (S1:scale (S P)=4*X) by apply lin3e774_residue.scaleS.
 destruct (lin3xd0_contact.short_facts P x R Ch M4 ltac:(fold T;lia) ltac:(fold T;rewrite S1;lia)) as (Tl & Tu & Tm & C0 & Cm & Cf).
 fold T in Tl,Tu,Tm,C0,Cm,Cf. fold X in Tl,Tu.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P4e:p4 P=X) by (rewrite p4_eq;reflexivity).
 assert (Up:65536*(X*X*(X*X))=p4 (Pnx P)).
 { rewrite p4_eq. unfold Pnx. replace (Z.of_nat (4*P+8)) with (Z.of_nat P+Z.of_nat P+(Z.of_nat P+Z.of_nat P)+8) by lia. rewrite !Z.pow_add_r by lia. unfold X,scale. ring. }
 assert (U2:X*X<=X*X*(X*X)) by nia.
 pose proof (bnE_form P Ch ltac:(lia)) as Bn.
 assert (Md:exists z,Z.of_nat P=4*z).
 { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [z E]. exists (Z.of_nat z). lia. }
 assert (L2:3*Z.of_N (LpN (2*P+2))=64*(X*X)-1).
 { pose proof (pow4_L (2*P+2)) as E. replace (Z.of_nat (S (2*P+2))) with (Z.of_nat P+Z.of_nat P+3) in E by lia.
   rewrite !Z.pow_add_r in E by lia. change (4^3) with 64 in E. unfold X,scale. lia. }
 set (cost:=lin3e775_walk.shortCost P P T) in *. set (bn:=Z.of_N (lin3v07_zero.bnE (2*P+2))) in *.
 assert (Key:X<=Z.of_N f-4-cost-bn /\ 0<=Z.of_N f-4-cost).
 { pose proof (lin3e17_law.cK_closed P) as CK.
   replace (16^Z.of_nat (S P)) with (16*(X*X)) in CK.
   2:{ unfold X,scale. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. replace 16 with (4*4) at 3 by reflexivity. rewrite Z.pow_mul_l. reflexivity. }
   change (4^Z.of_nat (S P)) with (scale (S P)) in CK. rewrite S1 in CK.
   assert (E2:16*scale (P+P-2)=X*X).
   { replace (P+P-2)%nat with ((P-1)+(P-1))%nat by lia. rewrite lin3e774_residue.scale_add.
     unfold X. replace P with (S (P-1)) at 3 4 by lia. rewrite lin3e774_residue.scaleS. ring. }
   refine (room_math X (Z.of_nat P) (Z.of_N (LpN P)) (Z.of_N f) cost bn (lin3e17_law.cK P) (scale (P+P-2)) T (12*Z.of_nat P+16+4*x) x
     (lin3e27_merge.OGc (S P) (lin3e9_unit.KR P) true) b c (lin3e9_unit.KR P) (lin3e227_upper.tollL P) (Z.of_N (LpN (2*P+2)))
     ltac:(lia) NA XX LA L2 E2 CK OG KE TE Fe (proj1 Eb) (proj1 Ec) eq_refl Te Hi _ _).
   - rewrite Cf. unfold lin3e775_walk.shortE,lin3e775_bill.evenValue,lin3e775_bill.afterValue. fold X. rewrite S1. change (lin3e9_unit.hdd true) with O. cbn [Z.of_nat Z.add]. lia.
   - rewrite Bn. lia. }
 split;[exact M4|]. split;[exact Ch|]. rewrite P4e,<-Up.
 assert (R4:forall g r,(r<4)%nat -> (rN g=r <-> Z.of_N g mod 4=Z.of_nat r)).
 { intros g r Hr. unfold rN. split;intro H. - rewrite <-H. rewrite N_nat_Z,N2Z.inj_mod. reflexivity.
   - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact H. }
 split;[split|split;[split|]].
 - apply (R4 _ 3%nat ltac:(lia)). rewrite Z2N.id by lia. rewrite KE. destruct Md as [z Md]. change (Z.of_nat 3) with 3. clear - X3 Md. lia.
 - rewrite Z2N.id by lia. lia.
 - apply (R4 _ 0%nat ltac:(lia)). unfold lin3xd0_row.shortG. fold T. rewrite Z2N.id by lia. change (Z.of_nat 0) with 0. lia.
 - unfold lin3xd0_row.shortG. fold T. rewrite Z2N.id by lia. lia.
 - assert (Rv:Z.of_N (lin3xd0_row.shortR P x f)=Z.of_N f-4-cost) by (unfold lin3xd0_row.shortR;fold T;fold cost;apply Z2N.id;exact (proj2 Key)).
   assert (Bl:(lin3v07_zero.bnE (2*P+2)<=lin3xd0_row.shortR P x f)%N) by (apply N2Z.inj_le;rewrite Rv;fold bn;lia).
   split;[exact Bl|]. rewrite N2Z.inj_sub by exact Bl. rewrite Rv. fold bn.
   split;[|split;[split;[exact (proj1 Key)|]|exact (conj Pb Rb)]].
   + apply (R4 _ 1%nat ltac:(lia)). rewrite N2Z.inj_sub by exact Bl. rewrite Rv. fold bn. destruct Md as [z Md]. change (Z.of_nat 1) with 1. clear - F1 Cm Bn Md. lia.
   + pose proof (N2Z.is_nonneg (lin3v07_zero.bnE (2*P+2))) as Bp. fold bn in Bp. rewrite <-Up in Fu. lia.
Qed.
