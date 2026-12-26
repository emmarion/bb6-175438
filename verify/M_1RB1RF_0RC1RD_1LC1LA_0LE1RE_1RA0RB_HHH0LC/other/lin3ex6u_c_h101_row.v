
From L3 Require lin3e11_inv lin3e20_zone lin3e221_loop lin3e257_div lin3e267_class lin3e271_full lin3e288_class lin3e288_reserve lin3e34_tr lin3e38_sz lin3e41_fin lin3e41_tow lin3e42_fast lin3e514_deficit lin3e525_tick lin3e530_ledger lin3e573_order lin3e665_align lin3e715_saved lin3e722_place lin3e722_price lin3e723_intro lin3e724_save lin3e724_tok lin3e737_ramp lin3e737_size lin3e93_sweep lin3ex6u_c_h50_bridge lin3h101_row lin3h32_line lin3h36_four lin3h40_route lin3h41_mass lin3h50_bridge lin3h51_adm lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e11_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_class lin3e288_reserve lin3e42_fast lin3e525_tick.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h41_mass lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation d5 := (lin3e267_class.d5K (level 5) 0 0 0).
Local Notation e6 := (towerD (level 5) 3 0 0 0).
Local Notation e7 := (towerD (level 5) 4 0 0 0).
Local Notation P4 := (Pnx up9).
Local Notation P5 := (Pnx (Pnx up9)).
Local Notation P6 := (Pnx (Pnx (Pnx up9))).
Local Notation P7 := (Pnx (Pnx (Pnx (Pnx up9)))).
Local Notation e3 := (e4 (level 5) 0).
Local Notation lv := lin3e34_tr.lvOf.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Local Notation richToken := lin3e724_tok.richToken.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation newL := lin3e34_tr.newL.
Local Notation lastPaid := lin3e525_tick.lastPaid.
Local Notation taggedGap := lin3e715_saved.taggedGap.
Local Notation train_cost := lin3e271_full.train_cost.
Local Notation token := lin3e257_div.token.
Local Notation hold := lin3e288_reserve.hold.
Local Notation save := lin3e288_reserve.save.
Local Notation qrowR := lin3h41_mass.qrowR.
Local Notation crsR := lin3h41_mass.crsR.
Local Notation cGR := lin3h41_mass.cGR.
Local Notation sttR := lin3h41_mass.sttR.
From L3 Require Import lin3h101_row.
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
Lemma early_mass u k v : (k<u /\ 3*k<=2*u+2) -> u<=U -> k<=K -> massG e W (cfL (dlam e) u k) v -> earlyPrice P v.
Proof.
 intros KU UU KK M. pose proof HR as (HD & HA & H4 & Hl & HW & Hin & Htest & Hcert).
 destruct (Htest u k v ltac:(lia) UU KK M) as ((Lo & Hi) & _).
 assert (L0:(0<=dlo e)%Z) by (destruct HD as (_ & _ & _ & X & _);exact X).
 pose proof (lin3e288_class.max_width e HD) as MW.
 split;[lia|]. split;[lia|].
 pose proof (lin3ex6u_c_h50_bridge.tag_mass e W x U K HR u k ltac:(lia)) as B.
 assert (E:v=lin3e530_ledger.tagged (dlam e) (dkap e) (x 0) (S u) k).
 { apply (lin3h50_bridge.vL_inj (dlam e) (dkap e));[lia|]. unfold lin3h32_line.massG in M,B. lia. }
 rewrite E. unfold lin3e530_ledger.tagged. replace (S u-1) with u by lia.
 change (lin3e530_ledger.passAt (dlam e) (dkap e) (x 0) u k) with (lin3e573_order.valueAt e (x 0) u k).
 destruct u as [|u'];[lia|].
 rewrite (lin3e665_align.aged_mark e (x 0) u' k HD ltac:(lia)). apply Hres.
Qed.
Lemma ladder_early u : forall rs k,
 ladderG e W u k rs -> (k+length rs<=u /\ 3*(k+length rs)<=2*u+5) -> u<=U -> k+length rs<=S K -> Forall (earlyPrice P) rs.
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
