From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e209_supply lin3e212_short lin3e223_place lin3e359_end lin3e373_cost lin3e476_step lin3e514_deficit lin3e565_seed lin3e584_plan lin3e584_row lin3e596_reserve lin3e597_height.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque P0K altitude contactHeight reserve_at.
Definition ceilingAt k := altitude k 1.
Definition leafAt k := S (Pnx (dP (profile k (S (k-7))))).
Lemma gate_lines k : let p:=Z.of_nat (P0K k) in
 (Z.of_nat (contactHeight k)=2045*p+4774 /\
  Z.of_nat (ceilingAt k)=4093*p+9554)%Z.
Proof.
 intros p. pose proof (jump_formula k) as J. fold (jump_at k) in J.
 destruct (reserve_prices k) as [A B]. destruct (first_cost k) as [C D].
 unfold next_size,end_size,tsize in J.
 unfold thirdSize,upstairs,upperP,Pnx,PK in A,B,C,D.
 unfold ceilingAt,p. lia.
Qed.
Lemma growth_cap k : 1<=k ->
 (Z.of_nat (ceilingAt (S k))=4*Z.of_nat (ceilingAt k)+16361)%Z.
Proof.
 intro H. pose proof (next_scale k H). pose proof (proj2 (gate_lines k)).
 pose proof (proj2 (gate_lines (S k))). lia.
Qed.
Lemma show_PL k i : PL k (S i)=Pnx (PL k i).
Proof. reflexivity. Qed.
From L3 Require Import lin3e472_room.
Local Open Scope nat_scope.
Lemma scale_large k : 7<=k -> (125607<=Z.of_nat (P0K k))%Z.
Proof.
 intro H. induction H;[rewrite seven_level;lia|].
 rewrite next_scale by lia. lia.
Qed.
