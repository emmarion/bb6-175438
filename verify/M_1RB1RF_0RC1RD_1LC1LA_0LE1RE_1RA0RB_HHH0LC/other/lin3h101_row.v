From L3 Require lin3e105_skel lin3e11_inv lin3e20_zone lin3e213_train lin3e227_upper lin3e257_div lin3e271_full lin3e288_class lin3e288_reserve lin3e38_sz lin3e41_tow lin3e42_fast lin3e530_ledger lin3e573_order lin3e665_align lin3e714_train lin3e715_saved lin3e722_gap lin3e722_place lin3e722_price lin3e723_intro lin3e724_save lin3e724_tok lin3e737_ramp lin3e737_size lin3e93_sweep lin3e9_inv lin3h32_line lin3h42_rect lin3h50_bridge.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e11_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_inv lin3e93_sweep lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e288_class lin3e288_reserve lin3e42_fast.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h42_rect.
Local Open Scope nat_scope.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Open Scope nat_scope.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Local Notation richToken := lin3e724_tok.richToken.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation taggedGap := lin3e715_saved.taggedGap.
Local Notation train_cost := lin3e271_full.train_cost.
Local Notation token := lin3e257_div.token.
Local Notation hold := lin3e288_reserve.hold.
Local Notation save := lin3e288_reserve.save.
Definition tokenGap (P:nat) (G:N) : Prop := exists z:Z, richToken P z /\ G=Z.to_N z.
Lemma token_tagged P G : tokenGap P G -> taggedGap (Pnx P) G.
Proof.
 intros (z & ((Lo & Hi) & Md) & ->). pose proof (lin3e213_train.four_pos (Pnx P)) as Po.
 split.
 - unfold lin3e714_train.ranged. rewrite Z2N.id by lia. lia.
 - apply Nat2Z.inj. unfold lin3e105_skel.rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. exact Md.
Qed.
Lemma hold_poly (A p L a Y z:Z) :
 (1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 -> 0<=a -> 4*a<=A -> 2048*(A*A)<=Y -> 4*Y<=z<=32*Y ->
  Y<=z-4+4*a-(24*L-9*p-4)-(8*L-3*p-4)<=64*Y)%Z.
Proof.
 intros HA Hp Hn HL Ha Ha2 HY Hz.
 assert (E:(1000000*A<=A*A)%Z) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma hold_between P G a :
 RegA P -> P mod 4=0 -> tokenGap P G -> earlyPrice P a ->
 (p4 (Pnx P)<=Z.of_N (hold P G a)<=64*p4 (Pnx P))%Z.
Proof.
 intros R D (z & (Z0 & _) & ->) (A0 & A1 & _).
 pose proof (proj1 R) as L. pose proof (proj1 L) as Big.
 pose proof (lin3e722_gap.paid_space P ltac:(lia)) as Sp. rewrite (p4_eq P) in Sp.
 pose proof (hold_poly _ _ _ a _ z (lin3e38_sz.A_big _ L) (Nat2Z.is_nonneg P) (lin3e38_sz.n_A _ L) (lin3e38_sz.L_A _ L)
   A0 A1 Sp Z0) as H.
 pose proof (lin3e213_train.four_pos (Pnx P)) as Po.
 unfold lin3e288_reserve.hold,lin3e9_inv.gz,lin3e227_upper.tollL.
 rewrite (Z2N.id z) by lia. rewrite (lin3e38_sz.KR_R P L),(lin3e38_sz.UK_R P L).
 rewrite Z2N.id by lia. lia.
Qed.
Section Row.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variables U K : nat.
Hypothesis HR : rowRect e W x U K.
Hypothesis Hres : forall y:Z, ((dlam e*y+dkap e) mod 4=3)%Z.
Hypothesis HP4 : dP e mod 4=0.
Local Notation P := (dP e).
Lemma reg_row : RegA P.
Proof. exact (proj1 (proj2 HR)). Qed.
Lemma early_mass u k v : k<u -> u<=U -> k<=K -> massG e W (cfL (dlam e) u k) v -> earlyPrice P v.
Proof.
 intros KU UU KK M. pose proof HR as (HD & HA & H4 & Hl & HW & Hin & Htest & Hcert).
 destruct (Htest u k v ltac:(lia) UU KK M) as ((Lo & Hi) & _).
 assert (L0:(0<=dlo e)%Z) by (destruct HD as (_ & _ & _ & X & _);exact X).
 pose proof (lin3e288_class.max_width e HD) as MW.
 split;[lia|]. split;[lia|].
 pose proof (lin3h50_bridge.tag_mass e W x U K HR u k ltac:(lia)) as B.
 assert (E:v=lin3e530_ledger.tagged (dlam e) (dkap e) (x 0) (S u) k).
 { apply (lin3h50_bridge.vL_inj (dlam e) (dkap e));[lia|]. unfold lin3h32_line.massG in M,B. lia. }
 rewrite E. unfold lin3e530_ledger.tagged. replace (S u-1) with u by lia.
 change (lin3e530_ledger.passAt (dlam e) (dkap e) (x 0) u k) with (lin3e573_order.valueAt e (x 0) u k).
 destruct u as [|u'];[lia|].
 rewrite (lin3e665_align.aged_mark e (x 0) u' k HD ltac:(lia)). apply Hres.
Qed.
Lemma ladder_early u : forall rs k,
 ladderG e W u k rs -> k+length rs<=u -> u<=U -> k+length rs<=S K -> Forall (earlyPrice P) rs.
Proof.
 induction rs as [|a rs IH];intros k L A B C;[constructor|].
 destruct L as [M L]. cbn [length] in A,C.
 constructor;[apply (early_mass u k a);(exact M||lia)|apply (IH (S k));(exact L||lia)].
Qed.
Lemma gaps_tagged rs : Forall (earlyPrice P) rs -> Forall (taggedGap P) (lin3e11_inv.gapsOf P rs).
Proof.
 intro F. unfold lin3e11_inv.gapsOf. rewrite Forall_map. refine (Forall_impl _ _ F).
 intros v (V0 & V1 & V3). pose proof (proj1 reg_row) as L.
 apply (lin3e715_saved.tagged_price P v L HP4);[|exact V3].
 rewrite (lin3e38_sz.AP_R P L). pose proof (lin3e38_sz.L_A P L) as LA. pose proof (lin3e38_sz.n_A P L) as NA.
 pose proof (lin3e38_sz.A_big P L) as AB. lia.
Qed.
Lemma fee_small b c : earlyPrice P b -> earlyPrice P c -> lin3e737_ramp.smallFee P (train_cost P b c).
Proof.
 intros Eb Ec. destruct (lin3e722_place.good_fee P b c reg_row HP4 Eb Ec) as ((Lo & _) & Rs).
 split;[split;[exact Lo|exact (lin3e737_size.small_charge P b c reg_row HP4 Eb Ec)]|exact Rs].
Qed.
Lemma token_gap b c d : earlyPrice P b -> earlyPrice P c -> earlyPrice P d ->
 tokenGap P (Z.to_N (token P d (train_cost P b c))-2)%N.
Proof.
 intros Eb Ec Ed. exists (token P d (train_cost P b c)-2)%Z.
 split;[exact (lin3e724_tok.returned_band P b c d reg_row HP4 Eb Ec Ed)|].
 rewrite Z2N.inj_sub by lia. reflexivity.
Qed.
Lemma word_price G a b : tokenGap P G -> earlyPrice P a -> earlyPrice P b ->
 lin3e723_intro.priceB P (save P G a b) /\ lin3e723_intro.residueB P (save P G a b)=3.
Proof. intros (z & Rz & ->) Ea Eb. exact (lin3e724_save.saved_price P a b z reg_row HP4 Ea Eb Rz). Qed.
End Row.
