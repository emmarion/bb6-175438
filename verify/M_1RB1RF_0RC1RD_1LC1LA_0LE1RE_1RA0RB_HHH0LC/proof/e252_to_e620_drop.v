(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e206_to_e482_bill e206_to_e618_low e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e37_to_e127_toti e38_to_e239_charge
 e39_to_e311_floor e39_to_w48_pow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e252_range.
Import lin3e27_geo lin3e38_k2 lin3e38_sz lin3e39_inst lin3e39_ncfz lin3e39_sz lin3e40_l3 lin3e40_w4 lin3e41_fin lin3e42_fast lin3e223_place lin3e236_deposit
 lin3e302_slope lin3e302_pure lin3e237_budget lin3e252_amount lin3e238_range.
Local Open Scope Z_scope.
Definition weight4 := 677418274301699724805134696232453601752095475284414832373794123475003440430074559043308154887991679511347513981668663896432036108304385.
Definition slope4 a :=
 247572534810839484784685580708944302360121090492586428707196700834474281442282796901405333755719501323005559975220734155879160032260572012810369865572232285894049273164307271302348800000*a^3-
 5549410503079524145603663431536259905553166121588327584229502270056691696669790583419348245549707062053892876260818883291797490518676490240*a^2-
 248783306720346233113552843486112087588821502366867096908599739903928819648207131078584960128*a+5576550308214145317735403743680887629090390004.
Definition lift4 a :=
 2709673097206798899220538784929814407008381903081278913247881440099645351455548920460900617946216529072116159396926046449121614165442573+slope4 a*weight4.
Lemma lam3_num : lam3=348534394263384082358462733980055476818149376.
Proof. vm_compute. reflexivity. Qed.
Lemma kap4_eq ka : kapT ka 2=kapLv lam3 (kap3K ka) (front3 ka).
Proof. rewrite (kapT_S ka 1). reflexivity. Qed.
Lemma lam4_eq : lamT 2=lamNext lam3.
Proof. exact (lamT_S 1). Qed.
Lemma lift4_row a : lift4 a=rowLift lam3 a.
Proof. unfold lift4,slope4,weight4,rowLift,rowSlope,spread,muL. rewrite lam3_num. cbv zeta. ring. Qed.
Lemma cost_const4 ka :
 (3<=ka)%nat -> let P:=front3 ka in
 4+CONL P=18*Z.of_nat P+17-64*4^Z.of_nat P.
Proof. intro K. exact (row_const _ (regA_PL ka 2 K)). Qed.
Lemma kap3_positive ka : (3<=ka)%nat -> 1<=kap3K ka.
Proof.
 intro K. rewrite kap3K_eq.
 pose proof (kapLv_form lam2 (kap2K ka) (upperP ka) 0) as E.
 pose proof (kap_positive ka K).
 pose proof (cost_const ka K) as D. cbv zeta in D.
 pose proof (regA_PL ka 1 K) as (R & _). change (RegSz (upperP ka)) in R.
 pose proof (A_big _ R). pose proof (n_A _ R).
 fold (upperP ka). unfold lamNext,muL,lam2 in E. unfold lam2. lia.
Qed.
Lemma factor4L P :
 factor P lam3=weight4*(10+(lam3-1)*lift4 (4^Z.of_nat P)).
Proof. rewrite factor_lift,lift4_row. reflexivity. Qed.
Lemma fourth_shift ka u : (3<=ka)%nat ->
 let P:=front3 ka in let a:=4^Z.of_nat P in
 budget4 ka u=4+CONL P+10*u+lift4 a*vL lam3 (kap3K ka) u.
Proof. intros K P a. rewrite lift4_row. apply row_budget. Qed.
Lemma fourth_factor ka u : (3<=ka)%nat ->
 let a:=4^Z.of_nat (front3 ka) in
 vL (lamT 2) (kapT ka 2) (budget4 ka u)=
 weight4*(10+(lam3-1)*lift4 a)*vL lam3 (kap3K ka) u.
Proof. intros K a. unfold a. rewrite <-factor4L,kap4_eq,lam4_eq. apply next_mass. Qed.
Definition tiny4 ka u :=
 0<=u /\ 1<=kap3K ka /\ 2^1100*vL lam3 (kap3K ka) u<=4^Z.of_nat (front3 ka).
Lemma reserve4 A k x M :
 0<=x -> 1<=k -> M<=A -> lam3^10*vL lam3 k x<=vL lam3 k M ->
 2^1100*vL lam3 k x<=A.
Proof.
 unfold vL. rewrite lam3_num. lia.
Qed.
Lemma fourth_range ka u : (3<=ka)%nat -> tiny4 ka u ->
 lo4K ka<=budget4 ka u<=M4K ka /\ 0<=vL (lamT 2) (kapT ka 2) (budget4 ka u).
Proof.
 intros K (U & J & V). rewrite kap4_eq,lam4_eq.
 apply (row_range (front3 ka) lam3 (kap3K ka) u (2^1082) ucb3 (regA_PL ka 2 K) lam3_ge U J);[|exact V|discriminate].
 intros a A. rewrite <-lift4_row. assert (a<=a^2) by nia. assert (a^2<=a^3) by nia. unfold lift4,slope4,weight4. lia.
Qed.
End lin3e252_range.

Module lin3e538_residue.
Import List lin3e252_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma lift4_zero a : exists b, lift4 a=lift4 0+a*b.
Proof.
 exists ((247572534810839484784685580708944302360121090492586428707196700834474281442282796901405333755719501323005559975220734155879160032260572012810369865572232285894049273164307271302348800000*a^2-
 5549410503079524145603663431536259905553166121588327584229502270056691696669790583419348245549707062053892876260818883291797490518676490240*a-248783306720346233113552843486112087588821502366867096908599739903928819648207131078584960128)*weight4).
 unfold lift4,slope4. ring.
Qed.
Local Opaque lift4.
End lin3e538_residue.

Module lin3e620_drop.
Import lin3e394_cross lin3e93_sweep.
Local Open Scope nat_scope.
Definition fundedDrop q e b r c l I j :=
 (Z.of_nat j<=8*p4 q)%Z /\ lin3e233_middle.middle q I /\
 before_drop q (e-2) I j l b r c.
End lin3e620_drop.
