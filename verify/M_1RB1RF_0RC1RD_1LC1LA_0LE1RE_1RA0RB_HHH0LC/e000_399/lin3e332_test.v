From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e123_chk lin3e331_unit lin3e327_plan lin3e123_data lin3e332_fast lin3e331_pack lin3e332_schedule lin3perf_tok lin3perf_tab.
From L3 Require lin3e83_law.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition lead5 := [send 5 1955 3; send 5 1955 4; L6K 5].
Definition walk5 := schedule 5 1741 432 (L6K 5) [] (tl five_plan).
Definition finalA := Z.to_N ((14-quick 5 1741 434)/3).
Definition pending5 := send 5 1739 434.
Definition corrected r :=
 A [g 1 31396 31397;g 1 31396 31397;d 1 15696;d 0 1] 1 31393 31394 :: tl (r5_xs r).
Definition first_classes := firstn 108 (corrected 0%Z).
Definition packed5 :=
 match pack 5 lead5 walk5 with
 | Some (ks,gs) => Some (ks++[packA gs (PK 5) finalA])
 | None => None end.
Definition test5 :=
 match packed5 with
 | None => false
 | Some ks => kobsb ks first_classes && gapb pending5 1 31396 31397 end.
Definition tm5 : Z := Eval vm_compute in tmod 5.
Lemma tm5_ok : tm5 = tmod 5. Proof. vm_cast_no_check (eq_refl tm5). Qed.
Definition lead5' : list av := let s := asend 5 tm5 (ladT 440) 1955 in [s 3; s 4; A6 (PK 5)].
Definition final' : av := along tm5 (tk 5 (ladT 440) 1741 434).
Definition short5 : bool :=
 (atable 5 tm5 (ladT 440) lead5' 1741 432 (tl five_plan) final' first_classes && agap 5 (asend 5 tm5 (ladT 440) 1739 434) 1 31396 31397)%bool.
Lemma short5_ok : short5 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Opaque pack atable agap kobsb gapb schedule asched.
Lemma table_ok : test5=true.
Proof.
 assert (H1 : (200 <= lin3e83_law.pK 5)%Z) by (apply Z.leb_le; vm_compute; reflexivity).
 assert (H2 : (0 <= 320 * lin3e83_law.uK 5 + 103 <= 2 ^ 100)%Z) by (split; apply Z.leb_le; vm_compute; reflexivity).
 assert (H3 : (0 <= 1479 * lin3e83_law.cqK 5)%Z) by (apply Z.leb_le; vm_compute; reflexivity).
 pose proof (tk_ok 5 H1 H2 H3 440) as T.
 assert (P : Forall2 (Rv 5) lead5 lead5').
 { unfold lead5, lead5'. cbv zeta. unfold asend, send.
   do 2 (apply Forall2_cons; [apply (aemit_ok 5 H1 tm5 tm5_ok); apply T|]). apply Forall2_cons; [unfold Rv; reflexivity|apply Forall2_nil]. }
 pose proof short5_ok as S. unfold short5 in S. apply andb_prop in S as [S1 S2].
 pose proof (atable_ok 5 H1 H2 H3 440 tm5 tm5_ok lead5 lead5' 1741 432 (tl five_plan) finalA final' first_classes P (along_ok 5 H1 tm5 tm5_ok _ _ (T _ _)) S1) as M.
 assert (G : gapb pending5 1 31396 31397 = true).
 { refine (agap_ok 5 H1 _ _ _ _ _ _ S2). apply (aemit_ok 5 H1 tm5 tm5_ok). apply T. }
 unfold test5, packed5, walk5. set (o := pack 5 lead5 _) in M |- *. clearbody o. destruct o as [[ks gs]|]; [|discriminate M]. rewrite M, G. reflexivity.
Qed.
