From L3 Require lin3e27_geo lin3e41_tow lin3e530_ledger lin3e570_row lin3h32_line lin3h50_bridge lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e27_geo lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e570_row lin3e530_ledger lin3h50_bridge.
Local Open Scope Z_scope.
Section Bridge.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variables U K : nat.
Hypothesis R : lin3x17_row.rowRect e W x U K.
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Local Notation r := (x 0%nat).
Lemma base_mass : vL l kp r=W.
Proof.
 destruct R as (_ & _ & _ & _ & _ & Hin & _). pose proof (Hin 0%nat ltac:(lia)) as A.
 unfold massG in A. change (l^Z.of_nat 0) with 1 in A. lia.
Qed.
Lemma input_mass u : massG e W (l^Z.of_nat u) (rowIn e r u).
Proof. unfold massG,rowIn. rewrite vL_input,base_mass. reflexivity. Qed.
Lemma tag_mass Q : forall j, (j<=Q)%nat -> massG e W (cfL l Q j) (tagged l kp r (S Q) j).
Proof.
 destruct R as (_ & _ & _ & Hl & _).
 induction Q as [|Q IH];intros j J.
 - replace j with 0%nat by lia. rewrite first_tagged by lia. rewrite cf_zero. apply input_mass.
 - induction j as [|j IHj].
   + rewrite first_tagged by lia. rewrite cf_zero. apply input_mass.
   + rewrite advance_tagged by lia. rewrite cf_next by lia.
     apply mass_mixG;[apply IHj|apply IH];lia.
Qed.
Lemma tag_pass Q j : tagged l kp r (S Q) j=passAt l kp r Q j.
Proof. unfold tagged. rewrite Nat.sub_succ,Nat.sub_0_r. reflexivity. Qed.
Lemma ladder_tags Q m : forall k, (k+m<=S Q)%nat -> ladderG e W Q k (map (tagged l kp r (S Q)) (seq k m)).
Proof.
 induction m as [|m IH];intros k H;[exact I|].
 cbn [seq map ladderG]. split;[apply tag_mass;lia|apply IH;lia].
Qed.
Lemma ladder_list u : ladderG e W u 0 (rowList e r (S u)).
Proof. unfold rowList,ledger. apply ladder_tags. pose proof (Nat.div_lt (S u) 2). lia. Qed.
Lemma ladder_list_at u v : v=S u -> ladderG e W u 0 (rowList e r v).
Proof. intros ->. apply ladder_list. Qed.
Lemma half_le u : (u/2<=u)%nat.
Proof. apply Nat.Div0.div_le_upper_bound;lia. Qed.
Lemma price_mass u : massG e W (cfL l u (u/2)) (rowPrice e r u).
Proof. unfold rowPrice. rewrite <-tag_pass. apply tag_mass. apply half_le. Qed.
End Bridge.
