From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e237_value lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e252_cycle lin3e39_sz lin3e252_link lin3e238_poly.
Local Open Scope Z_scope.
Definition weight4 := 677418274301699724805134696232453601752095475284414832373794123475003440430074559043308154887991679511347513981668663896432036108304385.
Definition linear4 u k :=
 944414271586759509218923876605775079193577160655635731130126157652828982082077273606150046648153855391124481044897059590034141890882819184783524603926460048502990560627735698341885*u+
 2709673097206798899220538784929814407008381903081278913247881440099645351455548920460900617946216529072116159396926046449121614165442573*k.
Definition slope4 a :=
 247572534810839484784685580708944302360121090492586428707196700834474281442282796901405333755719501323005559975220734155879160032260572012810369865572232285894049273164307271302348800000*a^3-
 5549410503079524145603663431536259905553166121588327584229502270056691696669790583419348245549707062053892876260818883291797490518676490240*a^2-
 248783306720346233113552843486112087588821502366867096908599739903928819648207131078584960128*a+5576550308214145317735403743680887629090390004.
Lemma lam3_num : lam3=348534394263384082358462733980055476818149376.
Proof. vm_compute. reflexivity. Qed.
Lemma delta4 ka u :
 next4 ka u-u=weight4*vL lam3 (kap3K ka) u.
Proof.
 unfold next4,T4G,rcG,scG,reG,vL,muL,weight4.
 generalize (kap3K ka). intro k. rewrite lam3_num. ring.
Qed.
Lemma slope4_all k K UK a O E p c D o e b u v :
 let f:=phiG lam3 k K UK (128*a) O E p c D (1024*(a*a)) o e b in
 f v-f u=15*slope4 a*(v-u).
Proof.
 intros f. unfold f,phiG,gfG,EBG,Psi15G,g3G,rdG,rcG,rbG,scG,reG,muL,slope4. rewrite lam3_num. ring.
Qed.
Lemma cost4_delta ka u v :
 cost4 ka v-cost4 ka u=15*slope4 (4^Z.of_nat (front3 ka))*(v-u).
Proof. unfold cost4. cbv zeta. rewrite third_ff. apply slope4_all. Qed.
Lemma cost4_sum ka u :
 give4 ka u+cost4 ka u=15*(linear4 u (kap3K ka)+CONL (front3 ka)).
Proof.
 unfold give4,cost4. cbv zeta. set (P:=front3 ka). unfold pc3.
 rewrite (EXphiG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (FF_LfG P) u).
 unfold SFG. unfold CONL,tollL,phi3,final3,odd3,pc3.
 f_equal. f_equal.
 generalize (kap3K ka). intro k. unfold linear4,rdG,rcG,rbG,scG,reG,muL. rewrite lam3_num. ring.
Qed.
