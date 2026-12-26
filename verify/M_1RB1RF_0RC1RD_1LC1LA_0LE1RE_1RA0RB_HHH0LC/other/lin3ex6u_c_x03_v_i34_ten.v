From L3 Require lin3e41_fin lin3ex6u_c_x03_v_i31_cert lin3ex6u_c_x03_v_i34_line lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_rows lin3i34_ten lin3x17_row lin3x21_open.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h32_rows.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
From L3 Require Import lin3i34_ten.
Theorem two_wide ka j kc jc kk : (9<=ka<=ka)%nat -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j ->
 rowRect (d3K ka kc jc kk) (W2 ka) (fun u=>am ka u) (208*4^(ka-6)+48) (104*4^(ka-6)+24).
Proof.
 intros K J Cert. pose proof (t_big ka ltac:(lia)) as T.
 assert (R:rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) (208*4^(ka-6)+48) (104*4^(ka-6)+24)).
 { apply (lin3ex6u_c_x03_v_i31_cert.two_rectJ ka j (848*4^(ka-6)) _ _ (210*4^(ka-6)+48) K J Cert).
   - intros Q HQ. exact (lin3ex6u_c_x03_v_i34_line.root_wide ka Q K HQ).
   - lia.
   - lia.
   - lia.
   - apply corner_wide. lia. }
 exact R.
Qed.
